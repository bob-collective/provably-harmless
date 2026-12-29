use rustc_hir::def::DefKind;
use rustc_hir::def_id::DefId;
use rustc_middle::ty::{self, GenericArg, GenericArgKind, Ty, TyCtxt, TypeVisitableExt, TypingEnv};
use std::collections::{HashMap, HashSet};

/// Service handles. Everything a program does passes through these, so tracking values through
/// them would connect every request to every other. The calls made on them are still recorded.
const HANDLES: &[&str] = &[
    "core::task::wake::",
    "diesel::pg::connection::",
    "diesel::r2d2::",
    "diesel_async::pg::AsyncPgConnection",
    "diesel_async::pooled_connection::",
    "deadpool",
    "r2d2::",
    "reqwest::async_impl::client::Client",
    "reqwest::blocking::client::Client",
    "tokio::runtime::",
    // A router holds the handlers, not what they answer. See `ANSWERS`.
    "axum::routing::",
    "utoipa_axum::router::",
    "tracing_core::metadata::",
    "tracing_core::callsite::",
];

/// Types that let a shared reference write.
const SHARED: &[&str] = &[
    "Mutex",
    "RwLock",
    "RefCell",
    "Cell",
    "OnceCell",
    "OnceLock",
    "UnsafeCell",
    "DashMap",
    "Cache",
    "Sender",
    "UnboundedSender",
    "SyncSender",
];

pub struct Types<'tcx> {
    pub tcx: TyCtxt<'tcx>,
    workspace: HashSet<String>,
    paths: HashMap<DefId, String>,
}

/// What a value of some type can hold.
#[derive(Default)]
pub struct Holds {
    /// Workspace structs and enums.
    pub own: Vec<DefId>,
    pub foreign: Vec<DefId>,
    /// Closures, async bodies and workspace functions used as values.
    pub code: Vec<DefId>,
    pub params: Vec<u32>,
    pub dynamic: Vec<String>,
    /// A function whose body we cannot see, such as `str::to_owned` in `.map(str::to_owned)`.
    pub unseen: bool,
}

impl<'tcx> Types<'tcx> {
    pub fn new(tcx: TyCtxt<'tcx>, workspace: &HashSet<String>) -> Self {
        Self {
            tcx,
            workspace: workspace.clone(),
            paths: HashMap::new(),
        }
    }

    pub fn is_own(&self, id: DefId) -> bool {
        id.is_local()
            || self
                .workspace
                .contains(self.tcx.crate_name(id.krate).as_str())
    }

    pub fn path(&mut self, id: DefId) -> String {
        if let Some(path) = self.paths.get(&id) {
            return path.clone();
        }
        let tcx = self.tcx;
        let path = if id.is_crate_root() {
            tcx.crate_name(id.krate).to_string()
        } else {
            match tcx.def_kind(id) {
                DefKind::Impl { .. } => match tcx.type_of(id).skip_binder().ty_adt_def() {
                    Some(adt) => self.path(adt.did()),
                    None => format!("<{}>", tcx.type_of(id).skip_binder()),
                },
                DefKind::Closure => format!("{}::{{closure}}", self.path(tcx.parent(id))),
                DefKind::Ctor(..) => self.path(tcx.parent(id)),
                _ => match tcx.opt_item_name(id) {
                    Some(name) => format!("{}::{name}", self.path(tcx.parent(id))),
                    None => self.path(tcx.parent(id)),
                },
            }
        };
        self.paths.insert(id, path.clone());
        path
    }

    pub fn hash(&self, id: DefId) -> String {
        self.tcx.def_path_hash(id).0.to_hex()
    }

    pub fn normal(&self, env: TypingEnv<'tcx>, ty: Ty<'tcx>) -> Ty<'tcx> {
        let ty = self.tcx.erase_and_anonymize_regions(ty);
        if ty.has_escaping_bound_vars() {
            return ty;
        }
        self.tcx
            .try_normalize_erasing_regions(env, ty::Unnormalized::new_wip(ty))
            .unwrap_or(ty)
    }

    pub fn is_handle(&mut self, ty: Ty<'tcx>) -> bool {
        let ty = ty.peel_refs();
        let ty::Adt(adt, args) = ty.kind() else {
            return false;
        };
        let path = self.path(adt.did());
        if path == "core::pin::Pin" {
            return args.types().next().is_some_and(|ty| self.is_handle(ty));
        }
        HANDLES.iter().any(|handle| path.starts_with(handle))
    }

    /// Whether writing through a copy of this value changes the original.
    pub fn aliases(&mut self, ty: Ty<'tcx>) -> bool {
        ty.walk().any(|arg| match arg.kind() {
            GenericArgKind::Type(ty) => match ty.kind() {
                ty::Ref(_, _, mutability) => mutability.is_mut(),
                // A type that borrows, such as `MutexGuard<'_, T>` or `Entry<'_, K, V>`, may write back.
                ty::Adt(adt, args) => {
                    !self.is_own(adt.did())
                        && (SHARED.contains(&self.tcx.item_name(adt.did()).as_str())
                            || args.regions().next().is_some())
                }
                _ => false,
            },
            _ => false,
        })
    }

    /// Whether everything a value of this type holds is tracked by field, so that the variable itself
    /// says nothing: a workspace struct, a closure, or a container of only those.
    pub fn inert(&self, ty: Ty<'tcx>) -> bool {
        match *ty.kind() {
            ty::Bool
            | ty::Never
            | ty::Closure(..)
            | ty::Coroutine(..)
            | ty::CoroutineClosure(..)
            | ty::FnDef(..) => true,
            ty::Ref(_, ty, _) | ty::RawPtr(ty, _) | ty::Slice(ty) | ty::Array(ty, _) => {
                self.inert(ty)
            }
            ty::Tuple(types) => types.iter().all(|ty| self.inert(ty)),
            ty::Adt(adt, args) => {
                let name = self.tcx.item_name(adt.did());
                self.is_own(adt.did())
                    || matches!(
                        name.as_str(),
                        "Global" | "RandomState" | "PhantomData" | "Infallible"
                    )
                    || args.types().next().is_some() && args.types().all(|ty| self.inert(ty))
            }
            _ => false,
        }
    }

    /// The success and error types of a `Result`, also inside `Option` or `Poll`.
    pub fn halves(&self, ty: Ty<'tcx>) -> Option<(Ty<'tcx>, Ty<'tcx>)> {
        let ty::Adt(adt, args) = ty.peel_refs().kind() else {
            return None;
        };
        match self.tcx.item_name(adt.did()).as_str() {
            _ if adt.did().is_local() => None,
            "Result" if args.types().count() == 2 => Some((args.type_at(0), args.type_at(1))),
            "ControlFlow" => Some((args.type_at(1), args.type_at(0))),
            "Option" | "Poll" => self.halves(args.type_at(0)),
            _ => None,
        }
    }

    /// Whether a value can hold only numbers, such as a query for one row by its id.
    pub fn numeric(&self, env: TypingEnv<'tcx>, ty: Ty<'tcx>) -> bool {
        match *ty.kind() {
            ty::Int(_) | ty::Uint(_) | ty::Float(_) | ty::Bool => true,
            ty::Ref(_, ty, _) | ty::Slice(ty) | ty::Array(ty, _) => self.numeric(env, ty),
            ty::Tuple(types) => types.iter().all(|ty| self.numeric(env, ty)),
            ty::Adt(_, args) => {
                let empty = !ty.has_param()
                    && !ty.has_aliases()
                    && self
                        .tcx
                        .layout_of(env.as_query_input(ty))
                        .is_ok_and(|layout| layout.is_zst());
                empty
                    || args.types().next().is_some() && args.types().all(|ty| self.numeric(env, ty))
            }
            _ => false,
        }
    }

    /// The elements of a tuple, also inside `Result`, `Option` or `Poll`. They are tracked apart.
    pub fn elements(&self, ty: Ty<'tcx>) -> usize {
        match *ty.peel_refs().kind() {
            ty::Tuple(types) if types.len() <= 16 => types.len(),
            ty::Adt(adt, args)
                if matches!(self.tcx.item_name(adt.did()).as_str(), "Option" | "Poll") =>
            {
                args.types().next().map_or(0, |ty| self.elements(ty))
            }
            _ => self
                .halves(ty)
                .map_or(0, |(success, _)| self.elements(success)),
        }
    }

    /// Kinds of plain data in a type. Workspace types are left out: their fields are tracked.
    pub fn leaves(&self, ty: Ty<'tcx>, found: &mut HashSet<String>) {
        match *ty.kind() {
            ty::Ref(_, ty, _) | ty::RawPtr(ty, _) => self.leaves(ty, found),
            ty::Slice(ty) | ty::Array(ty, _) => self.leaves(ty, found),
            ty::Tuple(types) => types.iter().for_each(|ty| self.leaves(ty, found)),
            ty::Str => drop(found.insert("text".into())),
            ty::Bool | ty::Never | ty::Closure(..) | ty::FnDef(..) => {}
            ty::Adt(adt, _) if self.is_own(adt.did()) => {}
            ty::Adt(adt, args) => {
                let name = self.tcx.item_name(adt.did());
                let standard = matches!(
                    self.tcx.crate_name(adt.did().krate).as_str(),
                    "core" | "alloc" | "std"
                );
                match name.as_str() {
                    "Global" | "RandomState" | "PhantomData" | "Infallible" => {}
                    "String" => drop(found.insert("text".into())),
                    // `Vec<T>` holds a `T`, but a `Response<Body>` is not a `Body`.
                    _ if standard && args.types().next().is_some() => {
                        args.types().for_each(|ty| self.leaves(ty, found));
                    }
                    _ => drop(found.insert(name.to_string())),
                }
            }
            _ => drop(found.insert(ty.to_string())),
        }
    }

    pub fn holds(&mut self, env: TypingEnv<'tcx>, ty: Ty<'tcx>) -> Holds {
        let mut holds = Holds::default();
        let ty = self.normal(env, ty);
        self.visit(env, ty, &mut holds, 0);
        holds
    }

    fn visit(&mut self, env: TypingEnv<'tcx>, ty: Ty<'tcx>, holds: &mut Holds, depth: usize) {
        if depth > 24 {
            return;
        }
        let depth = depth + 1;
        match *ty.kind() {
            ty::Adt(adt, args) => {
                let id = adt.did();
                if self.is_own(id) {
                    if holds.own.contains(&id) {
                        return;
                    }
                    holds.own.push(id);
                } else if !holds.foreign.contains(&id) {
                    holds.foreign.push(id);
                }
                let transforms = self.transforms(env, ty);
                for ty in args.types() {
                    if !transforms || self.is_code(ty) {
                        self.visit(env, ty, holds, depth);
                    }
                }
            }
            ty::Closure(id, _) | ty::CoroutineClosure(id, _) | ty::Coroutine(id, _) => {
                holds.code.push(id);
                // The caller of `|x| async { .. }` goes on to run the async body.
                if let Some(output) = self.output(ty).filter(|output| self.is_code(*output)) {
                    self.visit(env, output, holds, depth);
                }
            }
            ty::FnDef(id, _) => {
                if self.is_own(id) {
                    holds.code.push(id);
                } else {
                    holds.unseen = true;
                }
            }
            ty::FnPtr(..) => holds.unseen = true,
            ty::Ref(_, ty, _) | ty::RawPtr(ty, _) | ty::Slice(ty) | ty::Array(ty, _) => {
                self.visit(env, ty, holds, depth)
            }
            ty::Tuple(types) => {
                for ty in types {
                    self.visit(env, ty, holds, depth);
                }
            }
            ty::Dynamic(predicates, _) => {
                holds.dynamic.push(self.dynamic(ty));
                for bound in predicates.projection_bounds() {
                    if let Some(ty) = bound.skip_binder().term.as_type() {
                        self.visit(env, ty, holds, depth);
                    }
                }
            }
            ty::Param(param) => holds.params.push(param.index),
            ty::Alias(_, alias) => {
                let args: Vec<GenericArg<'tcx>> = alias.args.iter().collect();
                for ty in args.into_iter().filter_map(|arg| arg.as_type()) {
                    self.visit(env, ty, holds, depth);
                }
            }
            _ => {}
        }
    }

    pub fn dynamic(&self, ty: Ty<'tcx>) -> String {
        self.tcx
            .erase_and_anonymize_regions(ty)
            .to_string()
            .replace("'{erased} ", "")
    }

    pub fn is_code(&self, ty: Ty<'tcx>) -> bool {
        matches!(
            ty.peel_refs().kind(),
            ty::Closure(..) | ty::CoroutineClosure(..) | ty::Coroutine(..) | ty::FnDef(..)
        )
    }

    /// An adapter such as `Map<I, F>` yields what its function returns, not what it reads.
    pub fn transforms(&self, env: TypingEnv<'tcx>, ty: Ty<'tcx>) -> bool {
        let ty::Adt(adt, args) = ty.peel_refs().kind() else {
            return false;
        };
        let unseen = |ty: Ty<'tcx>| match *ty.peel_refs().kind() {
            ty::FnDef(id, _) => !self.is_own(id),
            ty::FnPtr(..) => true,
            _ => false,
        };
        !self.is_own(adt.did())
            && !args.types().any(unseen)
            && args.types().any(|ty| {
                self.output(ty).is_some_and(|output| {
                    let output = self.normal(env, output);
                    !(output.is_unit() || output.is_bool())
                })
            })
    }

    pub fn output(&self, ty: Ty<'tcx>) -> Option<Ty<'tcx>> {
        Some(match *ty.peel_refs().kind() {
            ty::Closure(_, args) => args.as_closure().sig().output().skip_binder(),
            ty::Coroutine(_, args) => args.as_coroutine().return_ty(),
            ty::FnDef(id, args) => {
                let signature = self
                    .tcx
                    .fn_sig(id)
                    .instantiate(self.tcx, args.skip_binder())
                    .skip_norm_wip();
                signature.output().skip_binder()
            }
            _ => return None,
        })
    }
}
