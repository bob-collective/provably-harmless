use crate::facts::{Branch, Call, Expr, Facts, Field, Formula, Function, Why};
use crate::types::Types;
use rustc_abi::FIRST_VARIANT;
use rustc_hir::def::DefKind;
use rustc_hir::def_id::{DefId, LOCAL_CRATE, LocalDefId};
use rustc_hir::{CoroutineDesugaring, CoroutineKind, CoroutineSource};
use rustc_middle::mir::{
    self, AggregateKind, BasicBlock, BinOp, Body, CastKind, Const, Operand, Place, PlaceTy,
    ProjectionElem, Rvalue, StatementKind, TerminatorKind, UnOp,
};
use rustc_middle::ty::adjustment::PointerCoercion;
use rustc_middle::ty::{
    self, GenericArgs, Instance, InstanceKind, ShimKind, Ty, TyCtxt, TypingEnv,
};
use rustc_span::{Span, Spanned};
use std::collections::{HashMap, HashSet};

/// Calls that hand back what they were given.
/// Answers of web handlers. The router that holds the handlers gives them to middleware through `Next::run`.
const ANSWERS: &str = "s|answers of web handlers";

const TRANSPARENT: &[&str] = &[
    "branch",
    "into_future",
    "new_unchecked",
    "poll",
    "deref",
    "deref_mut",
    "clone",
    "borrow",
    "as_ref",
    "as_deref",
    "from_residual",
    "into_iter",
    "to_owned",
    "get_context",
];

/// Traits that cannot make a value out of something else.
const INERT: &[&str] = &[
    "core::marker::",
    "core::clone::",
    "core::fmt::",
    "core::cmp::",
    "core::hash::",
    "core::ops::drop",
];

enum Target<'tcx> {
    Own(DefId, GenericArgs<'tcx>),
    /// Arguments arrive as one tuple.
    Closure(DefId),
    Param(u32),
    Dynamic(String),
    Foreign {
        id: DefId,
        open: Option<String>,
    },
    Pointer,
}

enum Def<'a, 'tcx> {
    Value(&'a Rvalue<'tcx>),
    Call(&'a Operand<'tcx>, &'a [Spanned<Operand<'tcx>>]),
}

struct Cx<'a, 'tcx> {
    body: &'a Body<'tcx>,
    promoted: &'a [Body<'tcx>],
    env: TypingEnv<'tcx>,
    me: String,
    /// Closures share the generic parameters of the function around them.
    root: String,
    path: usize,
    defs: HashMap<mir::Local, Vec<Def<'a, 'tcx>>>,
    names: HashMap<mir::Local, String>,
}

struct Extractor<'tcx> {
    tcx: TyCtxt<'tcx>,
    types: Types<'tcx>,
    facts: Facts,
    reach: HashMap<(DefId, Ty<'tcx>), Option<Reach>>,
}

/// The type parameters whose values can end up in a result, and whether plain data can as well.
#[derive(Clone)]
struct Reach {
    params: HashSet<u32>,
    plain: bool,
}

#[derive(Clone, Copy, PartialEq)]
enum Half {
    Success,
    Failure,
}

/// Which results of the functions inside an argument count.
#[derive(Clone, Copy)]
enum Returns {
    Everything,
    Success,
    Nothing,
}

/// An argument or a result of an outside function. A `Result` takes two.
struct Slot<'tcx> {
    node: Option<usize>,
    ty: Ty<'tcx>,
    declared: Option<Ty<'tcx>>,
    half: Option<Half>,
}

pub fn extract<'tcx>(tcx: TyCtxt<'tcx>, workspace: &HashSet<String>) -> Facts {
    let mut bodies = Vec::new();
    for id in tcx.hir_body_owners() {
        if matches!(tcx.def_kind(id), DefKind::AnonConst) {
            continue;
        }
        let (body, promoted) = tcx.mir_promoted(id);
        if !body.is_stolen() {
            let promoted = if promoted.is_stolen() {
                vec![]
            } else {
                promoted.borrow().raw.clone()
            };
            bodies.push((id, body.borrow().clone(), promoted));
        } else if tcx.is_const_fn(id.to_def_id()) {
            bodies.push((id, tcx.mir_for_ctfe(id).clone(), vec![]));
        }
    }
    let krate = tcx.crate_name(LOCAL_CRATE).to_string();
    let mut facts = Facts::default();
    facts.krate = krate;
    let mut x = Extractor {
        tcx,
        types: Types::new(tcx, workspace),
        facts,
        reach: HashMap::new(),
    };
    x.items();
    for (id, body, promoted) in &bodies {
        x.body(*id, body, promoted);
    }
    x.facts
}

impl<'tcx> Extractor<'tcx> {
    fn at(&mut self, span: Span) -> usize {
        let source = self.tcx.sess.source_map();
        let start = source.lookup_char_pos(span.source_callsite().lo());
        let file = start.file.name.prefer_local_unconditionally().to_string();
        self.facts.name(format!("{file}:{}", start.line))
    }

    fn gathered(&mut self, id: DefId) -> usize {
        let path = self.types.path(id);
        self.facts.name(format!("t|{path}"))
    }

    /// The numbers among what a value of this type holds.
    fn counted(&mut self, id: DefId) -> usize {
        let path = self.types.path(id);
        self.facts.name(format!("n|{path}"))
    }

    fn scattered(&mut self, id: DefId) -> usize {
        let path = self.types.path(id);
        self.facts.name(format!("s|{path}"))
    }

    fn returned(&mut self, id: DefId) -> usize {
        let hash = self.types.hash(id);
        self.facts.name(format!("l|{hash}|0"))
    }

    fn entry(&mut self, id: DefId) -> usize {
        let hash = self.types.hash(id);
        self.facts.name(format!("b|{hash}|0"))
    }

    /// Where a function leaves its result. The error comes last.
    fn yields(&mut self, id: DefId) -> Vec<usize> {
        let returned = self.returned(id);
        let mut nodes = vec![returned];
        if !matches!(self.tcx.def_kind(id), DefKind::Ctor(..))
            && let Some(output) = self.types.output(self.tcx.type_of(id).skip_binder())
        {
            for i in 0..self.types.elements(output) {
                nodes.push(self.element(returned, i));
            }
        }
        nodes.push(self.failure(returned));
        nodes
    }

    fn parameter_types(&mut self, id: DefId) -> Vec<Ty<'tcx>> {
        let tcx = self.tcx;
        if tcx.is_coroutine(id) {
            return vec![];
        }
        if !tcx.is_closure_like(id) {
            return tcx.fn_sig(id).skip_binder().inputs().skip_binder().to_vec();
        }
        let inputs = match *tcx.type_of(id).skip_binder().kind() {
            ty::Closure(_, args) => args.as_closure().sig().inputs().skip_binder()[0],
            ty::CoroutineClosure(_, args) => {
                args.as_coroutine_closure()
                    .coroutine_closure_sig()
                    .skip_binder()
                    .tupled_inputs_ty
            }
            _ => return vec![],
        };
        let ty::Tuple(inputs) = inputs.kind() else {
            return vec![];
        };
        inputs.iter().collect()
    }

    /// The parameters of a function, without a closure's own environment, and the places of each.
    fn parameters(&mut self, id: DefId) -> Vec<Vec<usize>> {
        let tcx = self.tcx;
        if let DefKind::Ctor(..) = tcx.def_kind(id) {
            let parent = tcx.parent(id);
            let (adt, variant) = match tcx.def_kind(parent) {
                DefKind::Variant => (
                    tcx.parent(parent),
                    tcx.adt_def(tcx.parent(parent))
                        .variant_index_with_id(parent),
                ),
                _ => (parent, FIRST_VARIANT),
            };
            let count = tcx.adt_def(adt).variant(variant).fields.len();
            return (0..count)
                .map(|i| vec![self.field(adt, variant, i)])
                .collect();
        }
        let hash = self.types.hash(id);
        let first = if tcx.is_closure_like(id) { 2 } else { 1 };
        let types = self.parameter_types(id);
        let places = types.into_iter().enumerate().map(|(i, ty)| {
            let node = self.facts.name(format!("l|{hash}|{}", first + i));
            if self.types.inert(ty) {
                vec![]
            } else {
                self.whole(node, ty)
            }
        });
        places.collect()
    }

    fn items(&mut self) {
        let tcx = self.tcx;
        for id in tcx.hir_crate_items(()).definitions() {
            let def = id.to_def_id();
            match tcx.def_kind(id) {
                DefKind::Struct | DefKind::Enum | DefKind::Union => self.adt(def),
                DefKind::Impl { of_trait: true } => self.implementation(def),
                DefKind::Const | DefKind::AssocConst
                    if !tcx.generics_of(id).requires_monomorphization(tcx) =>
                {
                    let env = TypingEnv::post_analysis_no_rigid_aliases(tcx, def);
                    let ty = tcx.type_of(id).instantiate_identity().skip_norm_wip();
                    let value = tcx.const_eval_poly(def).ok();
                    if let Some(value) =
                        value.and_then(|v| self.literal(env, Const::Val(v, ty), ty))
                    {
                        let path = self.types.path(def);
                        self.facts.constants.push((path, value));
                    }
                }
                _ => {}
            }
        }
    }

    fn adt(&mut self, id: DefId) {
        let tcx = self.tcx;
        let env = TypingEnv::post_analysis_no_rigid_aliases(tcx, id);
        let (whole, parts) = (self.gathered(id), self.scattered(id));
        let ty = self.types.path(id);
        let at = self.at(tcx.def_span(id));
        for (index, variant) in tcx.adt_def(id).variants().iter_enumerated() {
            for (i, field) in variant.fields.iter().enumerate() {
                let node = self.field(id, index, i);
                let shape = tcx
                    .type_of(field.did)
                    .instantiate_identity()
                    .skip_norm_wip();
                let holds = self.types.holds(env, shape);
                self.facts.flow(node, whole, Why::Within, at);
                self.facts.flow(parts, node, Why::Within, at);
                let numbers = self.counted(id);
                if self.types.numeric(env, shape) {
                    self.facts.flow(node, numbers, Why::Within, at);
                }
                for own in holds.own.into_iter().filter(|own| *own != id) {
                    let (inner, inner_parts) = (self.gathered(own), self.scattered(own));
                    self.facts.flow(inner, whole, Why::Within, at);
                    self.facts.flow(parts, inner_parts, Why::Within, at);
                    let inner_numbers = self.counted(own);
                    self.facts.flow(inner_numbers, numbers, Why::Within, at);
                }
                let types = holds
                    .foreign
                    .into_iter()
                    .map(|id| self.types.path(id))
                    .collect();
                self.facts.fields.push(Field {
                    ty: ty.clone(),
                    name: self.facts.names[node]
                        .rsplit('.')
                        .next()
                        .unwrap()
                        .to_owned(),
                    node,
                    shape: shape.to_string(),
                    types,
                });
            }
        }
    }

    /// A call through a trait reaches every implementation. Code outside the workspace can call
    /// the implementations of any value it is given.
    fn implementation(&mut self, id: DefId) {
        let tcx = self.tcx;
        let own = tcx
            .type_of(id)
            .skip_binder()
            .ty_adt_def()
            .map(|adt| adt.did())
            .filter(|id| self.types.is_own(*id));
        let of = tcx.impl_trait_ref(id).skip_binder().def_id;
        let path = self.types.path(of);
        let routine = [
            "core::fmt::",
            "core::clone::",
            "core::cmp::",
            "core::hash::",
            "core::marker::",
            "serde",
        ];
        if routine.iter().any(|prefix| path.starts_with(prefix)) {
            return;
        }
        for item in tcx
            .associated_items(id)
            .in_definition_order()
            .filter(|item| item.is_fn())
        {
            let Some(method) = item.trait_item_def_id() else {
                continue;
            };
            let at = self.at(tcx.def_span(item.def_id));
            let (method, to) = (self.types.hash(method), self.types.hash(item.def_id));
            let mut froms = vec![method.clone()];
            if let Some(adt) = tcx.type_of(id).skip_binder().ty_adt_def() {
                froms.push(format!("{method}@{}", self.types.path(adt.did())));
            }
            let signature = tcx.fn_sig(item.def_id).skip_binder().skip_binder();
            let (inputs, output) = (signature.inputs(), signature.output());
            let count = inputs.len();
            let (inner, entry) = (self.returned(item.def_id), self.entry(item.def_id));
            for from in froms {
                for i in 1..=count {
                    let (a, b) = (
                        self.facts.name(format!("l|{from}|{i}")),
                        self.facts.name(format!("l|{to}|{i}")),
                    );
                    for (a, b) in self
                        .whole(a, inputs[i - 1])
                        .into_iter()
                        .zip(self.whole(b, inputs[i - 1]))
                    {
                        self.facts.flow(a, b, Why::Dynamic, at);
                    }
                }
                let (outer, start) = (
                    self.facts.name(format!("l|{from}|0")),
                    self.facts.name(format!("b|{from}|0")),
                );
                for (inner, outer) in self
                    .whole(inner, output)
                    .into_iter()
                    .zip(self.whole(outer, output))
                {
                    self.facts.flow(inner, outer, Why::Dynamic, at);
                }
                self.facts.step(start, entry);
            }
            if let Some(own) = own.filter(|_| !self.types.is_own(of)) {
                let whole = self.gathered(own);
                for node in self.yields(item.def_id) {
                    self.facts.flow(node, whole, Why::Within, at);
                }
                let given = self.given(own);
                self.facts.step(given, entry);
            }
        }
    }

    /// Reached when a value of this type is handed to code outside the workspace.
    fn given(&mut self, id: DefId) -> usize {
        let path = self.types.path(id);
        self.facts.name(format!("g|{path}"))
    }

    fn field(&mut self, id: DefId, variant: rustc_abi::VariantIdx, i: usize) -> usize {
        let adt = self.tcx.adt_def(id);
        let variant = adt.variant(variant);
        let path = self.types.path(id);
        let field = variant
            .fields
            .iter()
            .nth(i)
            .map_or("?", |f| f.name.as_str());
        let of = if adt.is_enum() {
            format!("{path}::{}", variant.name)
        } else {
            path
        };
        self.facts.name(format!("f|{of}.{field}"))
    }

    fn captured(&mut self, id: DefId, i: usize) -> usize {
        let hash = self.types.hash(id);
        self.facts.name(format!("f|{hash}.{i}"))
    }

    fn body(&mut self, id: LocalDefId, body: &Body<'tcx>, promoted: &[Body<'tcx>]) {
        let tcx = self.tcx;
        let def = id.to_def_id();
        let mut cx = Cx {
            body,
            promoted,
            env: TypingEnv::post_analysis_no_rigid_aliases(tcx, def),
            me: self.types.hash(def),
            root: self.types.hash(tcx.typeck_root_def_id(def)),
            path: 0,
            defs: HashMap::new(),
            names: HashMap::new(),
        };
        let path = self.types.path(def);
        cx.path = self.facts.name(path.clone());
        for info in &body.var_debug_info {
            if let mir::VarDebugInfoContents::Place(place) = info.value
                && place.projection.is_empty()
            {
                cx.names
                    .entry(place.local)
                    .or_insert_with(|| info.name.to_string());
            }
        }
        for data in body.basic_blocks.iter() {
            for statement in &data.statements {
                if let StatementKind::Assign(assign) = &statement.kind
                    && assign.0.projection.is_empty()
                {
                    cx.defs
                        .entry(assign.0.local)
                        .or_default()
                        .push(Def::Value(&assign.1));
                }
            }
            if let TerminatorKind::Call {
                func,
                args,
                destination,
                ..
            } = &data.terminator().kind
                && destination.projection.is_empty()
            {
                cx.defs
                    .entry(destination.local)
                    .or_default()
                    .push(Def::Call(func, args));
            }
        }
        let live = self.live(&cx);
        let entry = self.block(&cx, mir::START_BLOCK);
        let at = self.at(tcx.def_span(def));
        self.facts.functions.push(Function {
            path: cx.path,
            entry,
            at,
        });
        // Calling an async function or closure starts its body and hands back what the body returns.
        if let Some(CoroutineKind::Desugared(CoroutineDesugaring::Async, source)) =
            tcx.coroutine_kind(def)
            && matches!(source, CoroutineSource::Fn | CoroutineSource::Closure)
        {
            let parent = tcx.parent(def);
            let (caller, inner, outer) = (
                self.entry(parent),
                self.returned(def),
                self.returned(parent),
            );
            self.facts.step(caller, entry);
            let output = body.return_ty();
            self.copy(inner, outer, output, Why::Direct, at);
        }
        if let DefKind::Static { .. } = tcx.def_kind(def) {
            let (from, to) = (
                self.local(&cx, mir::RETURN_PLACE),
                self.facts.name(format!("s|{path}")),
            );
            self.both(from, to, Why::Direct, at);
        }
        for (bb, data) in body
            .basic_blocks
            .iter_enumerated()
            .filter(|(bb, _)| live.contains(bb))
        {
            for statement in &data.statements {
                if let StatementKind::Assign(assign) = &statement.kind {
                    let at = self.at(statement.source_info.span);
                    self.assign(&cx, bb, assign.0, &assign.1, at);
                }
            }
            self.terminator(&cx, bb, data.terminator());
        }
        let simple = matches!(tcx.def_kind(def), DefKind::Fn | DefKind::AssocFn)
            && body
                .basic_blocks
                .iter()
                .all(|data| !matches!(data.terminator().kind, TerminatorKind::SwitchInt { .. }))
            && body.return_ty().is_integral();
        if simple {
            let body = self.expression(&cx, mir::RETURN_PLACE, 0);
            self.facts.formulas.push(Formula { path, body });
        }
    }

    /// Blocks that can run once constant conditions such as `cfg!` are decided.
    fn live(&mut self, cx: &Cx<'_, 'tcx>) -> HashSet<BasicBlock> {
        let mut live = HashSet::from([mir::START_BLOCK]);
        let mut queue = vec![mir::START_BLOCK];
        while let Some(bb) = queue.pop() {
            for next in self.successors(cx, bb) {
                if live.insert(next) {
                    queue.push(next);
                }
            }
        }
        live
    }

    fn successors(&mut self, cx: &Cx<'_, 'tcx>, bb: BasicBlock) -> Vec<BasicBlock> {
        match &cx.body.basic_blocks[bb].terminator().kind {
            TerminatorKind::Goto { target, .. }
            | TerminatorKind::Drop { target, .. }
            | TerminatorKind::Assert { target, .. }
            | TerminatorKind::FalseEdge {
                real_target: target,
                ..
            }
            | TerminatorKind::FalseUnwind {
                real_target: target,
                ..
            }
            | TerminatorKind::Yield { resume: target, .. } => vec![*target],
            TerminatorKind::Call { target, .. } => target.iter().copied().collect(),
            TerminatorKind::InlineAsm { targets, .. } => targets.to_vec(),
            TerminatorKind::SwitchInt { discr, targets } => {
                let known = match discr {
                    Operand::Constant(_) => self.constants(cx, discr, 0),
                    Operand::Copy(place) | Operand::Move(place)
                        if place.projection.is_empty()
                            && cx.defs.get(&place.local).is_some_and(|d| d.len() == 1) =>
                    {
                        self.constants(cx, discr, 0)
                    }
                    _ => vec![],
                };
                match known.first().and_then(|value| value.parse().ok()) {
                    Some(value) => vec![targets.target_for_value(value)],
                    None => targets.all_targets().to_vec(),
                }
            }
            _ => vec![],
        }
    }

    fn local(&mut self, cx: &Cx<'_, 'tcx>, local: mir::Local) -> usize {
        self.facts.name(format!("l|{}|{}", cx.me, local.as_usize()))
    }

    fn block(&mut self, cx: &Cx<'_, 'tcx>, block: BasicBlock) -> usize {
        self.facts.name(format!("b|{}|{}", cx.me, block.as_usize()))
    }

    /// A field of a workspace type stands for that field in every value of the type.
    fn place(&mut self, cx: &Cx<'_, 'tcx>, place: Place<'tcx>) -> usize {
        let mut node = None;
        let mut ty = PlaceTy::from_ty(cx.body.local_decls[place.local].ty);
        let mut failed = false;
        let mut element = None;
        for elem in place.projection {
            if let ProjectionElem::Downcast(Some(name), _) = elem {
                failed |=
                    matches!(name.as_str(), "Err" | "Break") && self.types.halves(ty.ty).is_some();
            }
            if let ProjectionElem::Field(i, _) = elem {
                match *ty.ty.kind() {
                    ty::Adt(adt, _) if self.types.is_own(adt.did()) => {
                        let variant = ty.variant_index.unwrap_or(FIRST_VARIANT);
                        node = Some(self.field(adt.did(), variant, i.as_usize()));
                        element = None;
                    }
                    ty::Closure(id, _) | ty::Coroutine(id, _) | ty::CoroutineClosure(id, _) => {
                        node = Some(self.captured(id, i.as_usize()));
                        element = None;
                    }
                    ty::Tuple(types) if types.len() <= 16 && element.is_none() && !failed => {
                        element = Some(i.as_usize());
                    }
                    _ => {}
                }
            }
            ty = ty.projection_ty(self.tcx, elem);
        }
        let node = node.unwrap_or_else(|| {
            let local = self.local(cx, place.local);
            if failed { self.failure(local) } else { local }
        });
        element.map_or(node, |i| self.element(node, i))
    }

    /// One element of a tuple. What is known only to be somewhere in the tuple may be in each.
    fn element(&mut self, node: usize, i: usize) -> usize {
        let element = format!("{}#{i}", self.facts.names[node]);
        let element = self.facts.name(element);
        let at = self.facts.name(String::new());
        self.facts.flow(node, element, Why::Direct, at);
        element
    }

    /// Every place that holds part of a value of this type.
    fn whole(&mut self, node: usize, ty: Ty<'tcx>) -> Vec<usize> {
        let mut nodes = vec![node];
        if self.types.halves(ty).is_some() {
            nodes.push(self.failure(node));
        }
        for i in 0..self.types.elements(ty) {
            nodes.push(self.element(node, i));
        }
        nodes
    }

    /// Moves all of a value into a place that does not tell its parts apart.
    fn pour(&mut self, from: usize, ty: Ty<'tcx>, to: usize, why: Why, at: usize) {
        for from in self.whole(from, ty) {
            self.facts.flow(from, to, why, at);
        }
    }

    /// Where a local or a call keeps its error. Fields do not separate the two.
    fn failure(&mut self, node: usize) -> usize {
        let name = &self.facts.names[node];
        if name.starts_with(['l', 'c']) && !name.ends_with('!') {
            let name = format!("{name}!");
            return self.facts.name(name);
        }
        node
    }

    fn operand(&mut self, cx: &Cx<'_, 'tcx>, operand: &Operand<'tcx>) -> Option<usize> {
        match operand {
            Operand::Copy(place) | Operand::Move(place) => Some(self.place(cx, *place)),
            Operand::Constant(constant) => constant.check_static_ptr(self.tcx).map(|id| {
                let path = self.types.path(id);
                self.facts.name(format!("s|{path}"))
            }),
            _ => None,
        }
    }

    fn both(&mut self, a: usize, b: usize, why: Why, at: usize) {
        self.facts.flow(a, b, why, at);
        self.facts.flow(b, a, why, at);
    }

    /// `to = from`. Writes through a mutable alias come back.
    fn copy(&mut self, from: usize, to: usize, ty: Ty<'tcx>, why: Why, at: usize) {
        if self.types.inert(ty) {
            return;
        }
        let pairs: Vec<_> = self
            .whole(from, ty)
            .into_iter()
            .zip(self.whole(to, ty))
            .collect();
        let aliases = self.types.aliases(ty) && !self.types.is_handle(ty);
        for (from, to) in pairs {
            self.facts.flow(from, to, why, at);
            if aliases {
                self.facts.flow(to, from, why, at);
            }
        }
    }

    fn assign(
        &mut self,
        cx: &Cx<'_, 'tcx>,
        bb: BasicBlock,
        to: Place<'tcx>,
        value: &Rvalue<'tcx>,
        at: usize,
    ) {
        let ty = to.ty(cx.body, self.tcx).ty;
        let node = self.place(cx, to);
        match value {
            Rvalue::Use(operand, _)
            | Rvalue::Repeat(operand, _)
            | Rvalue::WrapUnsafeBinder(operand, _) => {
                if let Some(from) = self.operand(cx, operand) {
                    self.copy(from, node, ty, Why::Direct, at);
                }
            }
            Rvalue::Ref(_, _, place)
            | Rvalue::RawPtr(_, place)
            | Rvalue::CopyForDeref(place)
            | Rvalue::Reborrow(_, _, place) => {
                let from = self.place(cx, *place);
                self.copy(from, node, ty, Why::Direct, at);
            }
            Rvalue::Cast(kind, operand, _) => {
                let from_ty = operand.ty(cx.body, self.tcx);
                if let Some(from) = self.operand(cx, operand) {
                    self.copy(from, node, ty, Why::Direct, at);
                    self.pour(from, from_ty, node, Why::Direct, at);
                }
                if let CastKind::PointerCoercion(coercion, _) = kind {
                    let holds = self.types.holds(cx.env, from_ty);
                    let target = self.types.holds(cx.env, ty);
                    if matches!(coercion, PointerCoercion::Unsize) {
                        for own in &holds.own {
                            if !target.own.contains(own) {
                                let whole = self.gathered(*own);
                                self.facts.flow(whole, node, Why::Within, at);
                            }
                        }
                    }
                    for id in holds.code {
                        self.erased(cx, bb, id, &target.dynamic, node, at);
                    }
                    if let ty::FnDef(id, _) = *from_ty.kind()
                        && self.types.is_own(id)
                    {
                        self.erased(cx, bb, id, &[], node, at);
                    }
                }
            }
            Rvalue::BinaryOp(op, operands) => {
                if !matches!(
                    op,
                    BinOp::Eq
                        | BinOp::Lt
                        | BinOp::Le
                        | BinOp::Ne
                        | BinOp::Ge
                        | BinOp::Gt
                        | BinOp::Cmp
                ) {
                    for operand in [&operands.0, &operands.1] {
                        if let Some(from) = self.operand(cx, operand) {
                            self.facts.flow(from, node, Why::Direct, at);
                        }
                    }
                }
            }
            Rvalue::UnaryOp(UnOp::Not | UnOp::Neg, operand) => {
                if let Some(from) = self.operand(cx, operand).filter(|_| !ty.is_bool()) {
                    self.facts.flow(from, node, Why::Direct, at);
                }
            }
            Rvalue::Aggregate(kind, operands) => {
                for (i, operand) in operands.iter_enumerated() {
                    let to = match **kind {
                        AggregateKind::Adt(id, variant, _, _, active) if self.types.is_own(id) => {
                            self.field(id, variant, active.unwrap_or(i).as_usize())
                        }
                        AggregateKind::Closure(id, _)
                        | AggregateKind::Coroutine(id, _)
                        | AggregateKind::CoroutineClosure(id, _) => self.captured(id, i.as_usize()),
                        AggregateKind::Adt(id, variant, ..)
                            if self.types.halves(ty).is_some()
                                && matches!(
                                    self.tcx.adt_def(id).variant(variant).name.as_str(),
                                    "Err" | "Break"
                                ) =>
                        {
                            self.failure(node)
                        }
                        AggregateKind::Tuple if operands.len() <= 16 => {
                            self.element(node, i.as_usize())
                        }
                        _ => node,
                    };
                    if let Some(from) = self.operand(cx, operand) {
                        let ty = operand.ty(cx.body, self.tcx);
                        self.copy(from, to, ty, Why::Direct, at);
                        // A tuple in a tuple, or a result in a list.
                        let nested =
                            matches!(**kind, AggregateKind::Tuple | AggregateKind::Array(_));
                        if nested && !self.types.inert(ty) {
                            self.pour(from, ty, to, Why::Direct, at);
                        }
                    }
                }
            }
            _ => {}
        }
    }

    /// A closure or async body disappears behind `dyn` or a function pointer.
    fn erased(
        &mut self,
        cx: &Cx<'_, 'tcx>,
        bb: BasicBlock,
        id: DefId,
        dynamic: &[String],
        node: usize,
        at: usize,
    ) {
        let (yields, entry, block) = (self.yields(id), self.entry(id), self.block(cx, bb));
        for &ret in &yields {
            self.facts.flow(ret, node, Why::Dynamic, at);
        }
        self.facts.step(block, entry);
        for name in dynamic {
            let (args, results) = (
                self.facts.name(format!("da|{name}")),
                self.facts.name(format!("dr|{name}")),
            );
            for &ret in &yields {
                self.facts.flow(ret, results, Why::Dynamic, at);
            }
            for param in self.parameters(id).into_iter().flatten() {
                self.facts.flow(args, param, Why::Dynamic, at);
            }
        }
    }

    fn terminator(
        &mut self,
        cx: &Cx<'_, 'tcx>,
        bb: BasicBlock,
        terminator: &mir::Terminator<'tcx>,
    ) {
        let block = self.block(cx, bb);
        let at = self.at(terminator.source_info.span);
        match &terminator.kind {
            TerminatorKind::SwitchInt { discr, targets } => {
                self.branch(cx, block, discr, targets, at)
            }
            TerminatorKind::Call {
                func,
                args,
                destination,
                fn_span,
                ..
            } => {
                self.call(cx, bb, func, args, Some(*destination), *fn_span);
            }
            TerminatorKind::TailCall {
                func,
                args,
                fn_span,
            } => self.call(cx, bb, func, args, None, *fn_span),
            _ => {}
        }
        for target in self.successors(cx, bb) {
            let to = self.block(cx, target);
            self.facts.step(block, to);
        }
    }

    fn branch(
        &mut self,
        cx: &Cx<'_, 'tcx>,
        block: usize,
        discr: &Operand<'tcx>,
        targets: &mir::SwitchTargets,
        at: usize,
    ) {
        let Some(local) = discr
            .place()
            .filter(|place| place.projection.is_empty())
            .map(|place| place.local)
        else {
            return;
        };
        let test = self.expression(cx, local, 0);
        if matches!(test, Expr::Const { .. }) {
            return;
        }
        let mut names: HashMap<u128, String> = HashMap::new();
        if let Some([Def::Value(Rvalue::Discriminant(of))]) = cx.defs.get(&local).map(Vec::as_slice)
        {
            if let Some(adt) = of
                .ty(cx.body, self.tcx)
                .ty
                .ty_adt_def()
                .filter(|adt| adt.is_enum())
            {
                if self.tcx.item_name(adt.did()).as_str() == "Poll" {
                    return;
                }
                for (index, value) in adt.discriminants(self.tcx) {
                    names.insert(value.val, adt.variant(index).name.to_string());
                }
            }
        } else if discr.ty(cx.body, self.tcx).is_bool() {
            names = HashMap::from([(0, "false".into()), (1, "true".into())]);
        }
        let mut arms = Vec::new();
        for (value, target) in targets.iter() {
            let name = names.remove(&value).unwrap_or_else(|| value.to_string());
            arms.push((name, self.block(cx, target)));
        }
        let mut rest: Vec<String> = names.into_values().collect();
        rest.sort();
        let otherwise = targets.otherwise();
        if !matches!(
            cx.body.basic_blocks[otherwise].terminator().kind,
            TerminatorKind::Unreachable
        ) {
            arms.push((rest.join("|"), self.block(cx, otherwise)));
        }
        self.facts.branches.push(Branch {
            block,
            test,
            arms,
            at,
            within: cx.path,
        });
    }

    fn resolve(&mut self, cx: &Cx<'_, 'tcx>, id: DefId, args: GenericArgs<'tcx>) -> Target<'tcx> {
        let tcx = self.tcx;
        let of_trait = tcx.trait_of_assoc(id);
        let calls = |of| {
            tcx.fn_trait_kind_from_def_id(of).is_some()
                || tcx.async_fn_trait_kind_from_def_id(of).is_some()
        };
        if of_trait.is_some_and(calls) {
            let mut ty = self.types.normal(cx.env, args.type_at(0)).peel_refs();
            while let Some(inner) = ty.boxed_ty() {
                ty = inner.peel_refs();
            }
            match *ty.kind() {
                ty::Closure(id, _) | ty::CoroutineClosure(id, _) => return Target::Closure(id),
                ty::FnDef(id, _) if self.types.is_own(id) => return Target::Closure(id),
                ty::Param(param) => return Target::Param(param.index),
                ty::Dynamic(..) => return Target::Dynamic(self.types.dynamic(ty)),
                _ => return Target::Pointer,
            }
        }
        if matches!(tcx.def_kind(id), DefKind::Ctor(..)) {
            return Target::Foreign { id, open: None };
        }
        let args = tcx
            .try_normalize_erasing_regions(cx.env, ty::Unnormalized::new_wip(args))
            .unwrap_or(args);
        match Instance::try_resolve(tcx, cx.env, id, args) {
            Ok(Some(instance)) => match instance.def {
                InstanceKind::Item(id) if tcx.is_closure_like(id) => Target::Closure(id),
                InstanceKind::Item(id) if self.types.is_own(id) => Target::Own(id, instance.args),
                InstanceKind::Shim(ShimKind::ClosureOnce { closure, .. }) => {
                    Target::Closure(closure)
                }
                InstanceKind::Virtual(id, _) if self.types.is_own(id) => Target::Own(id, args),
                InstanceKind::Virtual(id, _) => Target::Foreign {
                    id,
                    open: Some(self.dispatch(cx, id, args)),
                },
                InstanceKind::Item(id) => Target::Foreign { id, open: None },
                _ => Target::Foreign { id, open: None },
            },
            _ if self.types.is_own(id) => Target::Own(id, args),
            _ => Target::Foreign {
                id,
                open: Some(self.dispatch(cx, id, args)),
            },
        }
    }

    /// Which implementations a trait call can reach: those of one type if the type is known.
    fn dispatch(&mut self, cx: &Cx<'_, 'tcx>, method: DefId, args: GenericArgs<'tcx>) -> String {
        let hash = self.types.hash(method);
        let Some(ty) = args.types().next() else {
            return hash;
        };
        match *self.types.normal(cx.env, ty).kind() {
            ty::Param(_) | ty::Alias(..) | ty::Dynamic(..) => hash,
            ty::Adt(adt, _) => format!("{hash}@{}", self.types.path(adt.did())),
            _ => format!("{hash}@"),
        }
    }

    fn call(
        &mut self,
        cx: &Cx<'_, 'tcx>,
        bb: BasicBlock,
        func: &Operand<'tcx>,
        args: &[Spanned<Operand<'tcx>>],
        destination: Option<Place<'tcx>>,
        span: Span,
    ) {
        let tcx = self.tcx;
        let at = self.at(span);
        let block = self.block(cx, bb);
        let node = self.facts.name(format!("c|{}|{}", cx.me, bb.as_usize()));
        let values: Vec<(Option<usize>, Ty<'tcx>)> = args
            .iter()
            .map(|arg| {
                (
                    self.operand(cx, &arg.node),
                    self.types.normal(cx.env, arg.node.ty(cx.body, tcx)),
                )
            })
            .collect();
        let result = destination.map(|place| {
            let ty = place.ty(cx.body, tcx).ty;
            (self.place(cx, place), self.types.normal(cx.env, ty))
        });
        let func_ty = func.ty(cx.body, tcx);
        let (target, named) = match *func_ty.kind() {
            ty::FnDef(id, generics) => (self.resolve(cx, id, generics.skip_binder()), Some(id)),
            _ => (Target::Pointer, None),
        };
        let callee = match (&target, named) {
            (Target::Own(id, _) | Target::Closure(id) | Target::Foreign { id, .. }, _) => {
                self.types.path(*id)
            }
            (_, Some(id)) => self.types.path(id),
            _ => "a function pointer".into(),
        };
        let mut types = Vec::new();
        for (_, ty) in &values {
            if self.types.is_handle(*ty) {
                continue;
            }
            for id in self.types.holds(cx.env, *ty).foreign {
                let path = self.types.path(id);
                types.push(self.facts.name(path));
            }
        }
        types.sort();
        types.dedup();
        let consts = args
            .iter()
            .flat_map(|arg| self.constants(cx, &arg.node, 0))
            .collect();
        let macros = span
            .macro_backtrace()
            .filter_map(|data| match data.kind {
                rustc_span::ExpnKind::Macro(_, name) => Some(name.to_string()),
                _ => None,
            })
            .collect();
        let callee_name = self.facts.name(callee);
        self.facts.calls.push(Call {
            node,
            block,
            callee: callee_name,
            consts,
            types,
            macros,
            at,
            within: cx.path,
        });

        match target {
            Target::Own(id, generics) => {
                self.call_own(cx, block, node, id, generics, &values, result, at)
            }
            Target::Closure(id) => {
                let entry = self.entry(id);
                self.facts.step(block, entry);
                let given = values.get(1).and_then(|(value, ty)| Some(((*value)?, *ty)));
                if let Some((value, ty)) = given {
                    let types: Vec<_> = if let ty::Tuple(types) = *ty.kind() {
                        types.iter().collect()
                    } else {
                        vec![]
                    };
                    for (i, nodes) in self.parameters(id).into_iter().enumerate() {
                        let (Some(&param), Some(ty)) = (nodes.first(), types.get(i)) else {
                            continue;
                        };
                        let from = if types.len() <= 16 {
                            self.element(value, i)
                        } else {
                            value
                        };
                        self.copy(from, param, *ty, Why::Direct, at);
                    }
                }
                if let Some((to, ty)) = result {
                    let from = self.returned(id);
                    self.copy(from, to, ty, Why::Direct, at);
                }
            }
            Target::Param(index) => {
                let given = self.facts.name(format!("pa|{}|{index}", cx.root));
                let returned = self.facts.name(format!("pr|{}|{index}", cx.root));
                let entry = self.facts.name(format!("pe|{}|{index}", cx.root));
                self.facts.step(block, entry);
                self.through(cx, &values, given, returned, result, at);
            }
            Target::Dynamic(name) => {
                let given = self.facts.name(format!("da|{name}"));
                let returned = self.facts.name(format!("dr|{name}"));
                self.through(cx, &values, given, returned, result, at);
            }
            Target::Pointer => {
                let from = self.operand(cx, func);
                if let (Some(from), Some((to, _))) = (from, result) {
                    self.facts.flow(from, to, Why::Dynamic, at);
                }
                self.call_foreign(cx, block, node, None, &values, result, at);
            }
            Target::Foreign { id, open } => {
                if let Some(hash) = open {
                    for (i, (value, _)) in values.iter().enumerate() {
                        let param = self.facts.name(format!("l|{hash}|{}", i + 1));
                        if let Some(value) = value {
                            self.facts.flow(*value, param, Why::Dynamic, at);
                        }
                    }
                    let returned = self.facts.name(format!("l|{hash}|0"));
                    let entry = self.facts.name(format!("b|{hash}|0"));
                    self.facts.flow(returned, node, Why::Dynamic, at);
                    self.facts.step(block, entry);
                }
                self.call_foreign(cx, block, node, Some(id), &values, result, at);
            }
        }
    }

    fn through(
        &mut self,
        cx: &Cx<'_, 'tcx>,
        values: &[(Option<usize>, Ty<'tcx>)],
        given: usize,
        returned: usize,
        result: Option<(usize, Ty<'tcx>)>,
        at: usize,
    ) {
        for (value, ty) in values.iter().skip(1) {
            if let Some(value) = value.filter(|_| !self.types.inert(*ty)) {
                self.pour(value, *ty, given, Why::Dynamic, at);
                if self.types.aliases(*ty) && !self.types.is_handle(*ty) {
                    self.facts.flow(given, value, Why::Dynamic, at);
                }
            }
            for own in self.types.holds(cx.env, *ty).own {
                let whole = self.gathered(own);
                self.facts.flow(whole, given, Why::Within, at);
            }
        }
        if let Some((to, _)) = result {
            for to in [to, self.failure(to)] {
                self.facts.flow(returned, to, Why::Dynamic, at);
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn call_own(
        &mut self,
        cx: &Cx<'_, 'tcx>,
        block: usize,
        node: usize,
        id: DefId,
        generics: GenericArgs<'tcx>,
        values: &[(Option<usize>, Ty<'tcx>)],
        result: Option<(usize, Ty<'tcx>)>,
        at: usize,
    ) {
        let tcx = self.tcx;
        let hash = self.types.hash(id);
        let entry = self.entry(id);
        self.facts.step(block, entry);
        let signature = tcx
            .fn_sig(id)
            .instantiate_identity()
            .skip_norm_wip()
            .skip_binder();
        let params = self.parameters(id);
        for (i, (value, ty)) in values.iter().enumerate() {
            if self.types.is_handle(*ty) {
                continue;
            }
            let param = params.get(i).and_then(|nodes| nodes.first().copied());
            if let Some(value) = value.filter(|_| !self.types.inert(*ty)) {
                if let Some(param) = param {
                    self.copy(value, param, *ty, Why::Direct, at);
                }
                self.pour(value, *ty, node, Why::Direct, at);
            }
            let holds = self.types.holds(cx.env, *ty);
            let generic = signature
                .inputs()
                .get(i)
                .is_some_and(|ty| mentions(*ty).next().is_some());
            for own in holds.own {
                let whole = self.gathered(own);
                self.facts.flow(whole, node, Why::Within, at);
                if let Some(param) = param.filter(|_| generic) {
                    self.facts.flow(whole, param, Why::Within, at);
                }
            }
        }
        for (index, ty) in generics.types().enumerate() {
            let index = index + generics.len() - generics.types().count();
            let holds = self.types.holds(cx.env, ty);
            let given = self.facts.name(format!("pa|{hash}|{index}"));
            let returned = self.facts.name(format!("pr|{hash}|{index}"));
            let entry = self.facts.name(format!("pe|{hash}|{index}"));
            for code in holds.code {
                let start = self.entry(code);
                for ret in self.yields(code) {
                    self.facts.flow(ret, returned, Why::Direct, at);
                }
                self.facts.step(entry, start);
                for param in self.parameters(code).into_iter().flatten() {
                    self.facts.flow(given, param, Why::Direct, at);
                }
            }
            for param in holds.params {
                let outer = self.facts.name(format!("pa|{}|{param}", cx.root));
                let outer_returned = self.facts.name(format!("pr|{}|{param}", cx.root));
                let outer_entry = self.facts.name(format!("pe|{}|{param}", cx.root));
                self.facts.flow(given, outer, Why::Direct, at);
                self.facts.flow(outer_returned, returned, Why::Direct, at);
                self.facts.step(entry, outer_entry);
            }
        }
        if let Some((to, ty)) = result {
            let from = self.returned(id);
            self.copy(from, to, ty, Why::Direct, at);
            if mentions(signature.output()).next().is_some() {
                let holds = self.types.holds(cx.env, ty);
                for own in holds.own {
                    if !self.carried(cx, values, own) {
                        let parts = self.scattered(own);
                        self.facts.flow(from, parts, Why::Rebuilt, at);
                    }
                }
            }
        }
    }

    fn carried(
        &mut self,
        cx: &Cx<'_, 'tcx>,
        values: &[(Option<usize>, Ty<'tcx>)],
        own: DefId,
    ) -> bool {
        values
            .iter()
            .any(|(_, ty)| self.types.holds(cx.env, *ty).own.contains(&own))
    }

    #[allow(clippy::too_many_arguments)]
    fn call_foreign(
        &mut self,
        cx: &Cx<'_, 'tcx>,
        block: usize,
        node: usize,
        id: Option<DefId>,
        values: &[(Option<usize>, Ty<'tcx>)],
        result: Option<(usize, Ty<'tcx>)>,
        at: usize,
    ) {
        let tcx = self.tcx;
        // `?` takes a result apart and puts the error back together.
        let part = id
            .map(|id| tcx.item_name(id).to_string())
            .unwrap_or_default();
        if let (Some(&(Some(from), from_ty)), Some((to, ty))) = (values.first(), result) {
            if part == "branch" && self.types.halves(ty).is_some() {
                return self.copy(from, to, ty, Why::Direct, at);
            }
            if part == "from_residual" {
                let (from, to) = (self.failure(from), self.failure(to));
                self.facts.flow(from, to, Why::Direct, at);
                let halves = (self.types.halves(from_ty), self.types.halves(ty));
                if let (Some((_, old)), Some((_, new))) = halves {
                    self.convert(cx, &[(Some(from), old, false)], new, at);
                }
                return;
            }
        }
        let signature = id.map(|id| {
            tcx.fn_sig(id)
                .instantiate_identity()
                .skip_norm_wip()
                .skip_binder()
        });
        let mut inputs = Vec::new();
        for (i, (value, ty)) in values.iter().enumerate() {
            let holds = self.types.holds(cx.env, *ty);
            for own in holds.own {
                let given = self.given(own);
                self.facts.step(block, given);
            }
            for param in holds.params {
                let entry = self.facts.name(format!("pe|{}|{param}", cx.root));
                self.facts.step(block, entry);
            }
            for id in holds.code {
                let entry = self.entry(id);
                self.facts.step(block, entry);
            }
            if self.types.is_handle(*ty) {
                continue;
            }
            let declared = signature.and_then(|signature| signature.inputs().get(i).copied());
            self.split(&mut inputs, *value, *ty, declared);
        }
        let mut outputs = Vec::new();
        if let Some((to, ty)) = result {
            self.split(
                &mut outputs,
                Some(to),
                ty,
                signature.map(|signature| signature.output()),
            );
        }
        let everything = self
            .facts
            .name(format!("i{}", &self.facts.names[node][1..]));
        for input in &inputs {
            self.receive(cx, input, everything, Returns::Everything, None, false, at);
        }
        self.feed(cx, node, id, values, &inputs, everything, at);
        for (value, ty) in values {
            if let Some(value) = value
                && self.types.aliases(*ty)
                && !self.types.is_handle(*ty)
            {
                self.facts.flow(everything, *value, Why::External, at);
            }
        }
        // A sink still sees what a call does not return.
        let sink = self
            .facts
            .name(format!("k{}", &self.facts.names[node][1..]));
        self.facts.flow(everything, sink, Why::Direct, at);
        if result.is_some_and(|(_, ty)| self.types.is_handle(ty)) {
            for (_, ty) in values {
                for id in self.types.holds(cx.env, *ty).code {
                    for returned in self.yields(id) {
                        let answers = self.facts.name(ANSWERS.into());
                        self.facts.flow(returned, answers, Why::External, at);
                    }
                }
            }
        }
        // Which handler answers, and with what, is unknown.
        let answered =
            part == "run" && id.is_some_and(|id| self.types.path(id).ends_with("Next::run"));
        if answered {
            let answers = self.facts.name(ANSWERS.into());
            self.facts.flow(answers, node, Why::Dynamic, at);
        }
        for output in outputs {
            let (Some(to), ty) = (output.node, output.ty) else {
                continue;
            };
            // A count says how many, not what.
            if ty.is_unit()
                || self.types.is_handle(ty)
                || matches!(part.as_str(), "len" | "count" | "capacity")
            {
                continue;
            }
            let from = if output.half == Some(Half::Failure) {
                self.failure(node)
            } else {
                node
            };
            let reach = id
                .zip(output.declared)
                .and_then(|(id, declared)| self.reach(id, declared));
            let transforms = self.types.transforms(cx.env, ty);
            let numeric = self.types.numeric(cx.env, ty);
            let mut passed = Vec::new();
            for input in &inputs {
                if transforms && !self.types.is_code(input.ty) {
                    continue;
                }
                if passes(&reach, input, output.half) {
                    // What an unseen function makes of the other arguments is anyone's guess.
                    if self.types.holds(cx.env, input.ty).unseen {
                        self.facts.flow(everything, from, Why::External, at);
                    }
                    let echo = reach.is_none()
                        && output.half == Some(Half::Failure)
                        && input.half.is_none();
                    let returns = if output.half == Some(Half::Success) {
                        Returns::Success
                    } else {
                        Returns::Everything
                    };
                    let vague = if answered {
                        Some(Why::Dynamic)
                    } else {
                        echo.then_some(Why::Echo)
                    };
                    self.receive(cx, input, from, returns, vague, numeric, at);
                    passed.push((input.node, input.ty, echo));
                }
            }
            if !self.types.inert(ty) {
                self.facts.flow(from, to, Why::External, at);
            }
            if self.types.aliases(ty) {
                // The two ends of a channel arrive as a pair: what goes into one comes out of the other.
                for i in 0..self.types.elements(ty) {
                    let element = self.element(to, i);
                    self.facts.flow(element, to, Why::External, at);
                }
                for (value, ty) in values {
                    if let Some(value) = value
                        && self.types.aliases(*ty)
                        && !self.types.is_handle(*ty)
                    {
                        self.facts.flow(to, *value, Why::External, at);
                    }
                }
            }
            self.convert(cx, &passed, ty, at);
        }
    }

    /// What an outside function passes to the functions it is given: those of its other arguments that
    /// its signature allows, and what these functions return if the types allow that, as in `fold`.
    #[allow(clippy::too_many_arguments)]
    fn feed(
        &mut self,
        cx: &Cx<'_, 'tcx>,
        node: usize,
        id: Option<DefId>,
        values: &[(Option<usize>, Ty<'tcx>)],
        inputs: &[Slot<'tcx>],
        everything: usize,
        at: usize,
    ) {
        let tcx = self.tcx;
        let mut code = Vec::new();
        for (i, (_, ty)) in values.iter().enumerate() {
            let holds = self.types.holds(cx.env, *ty);
            for name in holds.dynamic {
                let given = self.facts.name(format!("da|{name}"));
                self.facts.flow(everything, given, Why::Dynamic, at);
            }
            let declared = id
                .filter(|_| self.types.is_code(*ty))
                .and_then(|id| self.accepts(id, i));
            code.extend(holds.code.into_iter().map(|id| (id, declared.clone())));
        }
        let functions: Vec<DefId> = code.iter().map(|(id, _)| *id).collect();
        let mut returned = HashSet::new();
        for (id, _) in &code {
            if let Some(output) = self.types.output(tcx.type_of(*id).skip_binder()) {
                self.types
                    .leaves(self.types.normal(cx.env, output), &mut returned);
            }
        }
        for (function, declared) in code {
            let types = self.parameter_types(function);
            for (i, (nodes, ty)) in self.parameters(function).into_iter().zip(types).enumerate() {
                let mut accepted = HashSet::new();
                self.types.leaves(ty, &mut accepted);
                for param in nodes {
                    if !accepted.is_disjoint(&returned) {
                        for &function in &functions {
                            for returned in self.yields(function) {
                                self.facts.flow(returned, param, Why::External, at);
                            }
                        }
                    }
                    let reach = declared
                        .as_ref()
                        .and_then(|types| types.get(i))
                        .zip(id)
                        .and_then(|(ty, id)| self.reach(id, *ty));
                    let given = match reach {
                        Some(_) => self.facts.name(format!(
                            "j{}|{function:?}|{i}",
                            &self.facts.names[node][1..]
                        )),
                        None => self
                            .facts
                            .name(format!("j{}", &self.facts.names[node][1..])),
                    };
                    for input in inputs
                        .iter()
                        .filter(|input| passes(&reach, input, None))
                        .collect::<Vec<_>>()
                    {
                        if !self.types.is_code(input.ty) {
                            self.receive(cx, input, given, Returns::Nothing, None, false, at);
                        }
                    }
                    self.facts.flow(given, param, Why::External, at);
                }
            }
        }
    }

    /// The declared parameters of a function that is argument `i` of an outside function.
    fn accepts(&mut self, id: DefId, i: usize) -> Option<Vec<Ty<'tcx>>> {
        let tcx = self.tcx;
        if matches!(tcx.def_kind(id), DefKind::Ctor(..)) {
            return None;
        }
        let signature = tcx
            .fn_sig(id)
            .instantiate_identity()
            .skip_norm_wip()
            .skip_binder();
        let ty::Param(param) = *signature.inputs().get(i)?.kind() else {
            return None;
        };
        for (clause, _) in tcx.clauses_of(id).instantiate_identity(tcx) {
            if let ty::ClauseKind::Trait(predicate) = clause.skip_norm_wip().kind().skip_binder() {
                let of = predicate.trait_ref;
                let calls = tcx.fn_trait_kind_from_def_id(of.def_id).is_some()
                    || tcx.async_fn_trait_kind_from_def_id(of.def_id).is_some();
                if calls && matches!(*of.self_ty().kind(), ty::Param(of) if of.index == param.index)
                {
                    let ty::Tuple(types) = *of.args.type_at(1).kind() else {
                        return None;
                    };
                    return Some(types.iter().collect());
                }
            }
        }
        None
    }

    fn split(
        &mut self,
        slots: &mut Vec<Slot<'tcx>>,
        node: Option<usize>,
        ty: Ty<'tcx>,
        declared: Option<Ty<'tcx>>,
    ) {
        let Some((success, failure)) = self.types.halves(ty) else {
            return slots.push(Slot {
                node,
                ty,
                declared,
                half: None,
            });
        };
        let (a, b) = match declared.and_then(|ty| self.types.halves(ty)) {
            Some((a, b)) => (Some(a), Some(b)),
            None => (declared, declared),
        };
        slots.push(Slot {
            node,
            ty: success,
            declared: a,
            half: Some(Half::Success),
        });
        let node = node.map(|node| self.failure(node));
        slots.push(Slot {
            node,
            ty: failure,
            declared: b,
            half: Some(Half::Failure),
        });
    }

    /// Everything an argument carries ends up in `to`.
    #[allow(clippy::too_many_arguments)]
    fn receive(
        &mut self,
        cx: &Cx<'_, 'tcx>,
        input: &Slot<'tcx>,
        to: usize,
        returns: Returns,
        vague: Option<Why>,
        numeric: bool,
        at: usize,
    ) {
        let why = |why| vague.unwrap_or(why);
        if let Some(value) = input.node.filter(|_| !self.types.inert(input.ty)) {
            self.pour(value, input.ty, to, why(Why::External), at);
        }
        let holds = self.types.holds(cx.env, input.ty);
        for own in holds.own {
            let whole = if numeric {
                self.counted(own)
            } else {
                self.gathered(own)
            };
            self.facts.flow(whole, to, why(Why::Within), at);
        }
        for id in holds.code {
            let mut yields = self.yields(id);
            match returns {
                Returns::Everything => {}
                Returns::Success => drop(yields.pop()),
                Returns::Nothing => yields.clear(),
            }
            for returned in yields {
                self.facts.flow(returned, to, why(Why::External), at);
            }
        }
        for param in holds.params {
            let returned = self.facts.name(format!("pr|{}|{param}", cx.root));
            self.facts.flow(returned, to, why(Why::Dynamic), at);
        }
        for name in holds.dynamic {
            let returned = self.facts.name(format!("dr|{name}"));
            self.facts.flow(returned, to, why(Why::Dynamic), at);
        }
    }

    /// An outside function built a workspace value from what it was given.
    fn convert(
        &mut self,
        cx: &Cx<'_, 'tcx>,
        inputs: &[(Option<usize>, Ty<'tcx>, bool)],
        ty: Ty<'tcx>,
        at: usize,
    ) {
        for own in self.types.holds(cx.env, ty).own {
            if inputs
                .iter()
                .any(|(_, ty, _)| self.types.holds(cx.env, *ty).own.contains(&own))
            {
                continue;
            }
            let parts = self.scattered(own);
            for (value, ty, echo) in inputs {
                let why = if *echo { Why::Echo } else { Why::Rebuilt };
                if let Some(value) = value.filter(|_| !self.types.inert(*ty)) {
                    self.pour(value, *ty, parts, why, at);
                }
                for id in self.types.holds(cx.env, *ty).own {
                    if self.tcx.adt_def(id).all_fields().next().is_some() {
                        let whole = self.gathered(id);
                        self.facts.flow(whole, parts, why, at);
                    }
                }
            }
        }
    }

    /// The type parameters of an outside function whose values can end up in part of its result.
    ///
    /// `Option<T>::map(self, f: F) -> Option<U>` cannot put the `T` into the result: it has no way
    /// to turn a `T` into a `U` other than calling `f`. But `str::parse<F: FromStr>(&self)` can build
    /// an `F` from the text, because of the bound. `None` means anything can end up there.
    fn reach(&mut self, id: DefId, output: Ty<'tcx>) -> Option<Reach> {
        if let Some(known) = self.reach.get(&(id, output)) {
            return known.clone();
        }
        let tcx = self.tcx;
        let answer = parametric(output).then(|| {
            let mut reach: HashSet<u32> = mentions(output).collect();
            let mut links: Vec<Vec<u32>> = Vec::new();
            let mut bounded: HashSet<u32> = HashSet::new();
            for (clause, _) in tcx.clauses_of(id).instantiate_identity(tcx) {
                match clause.skip_norm_wip().kind().skip_binder() {
                    ty::ClauseKind::Trait(predicate) => {
                        let of = predicate.trait_ref;
                        if tcx.fn_trait_kind_from_def_id(of.def_id).is_none() {
                            links.push(of.args.types().flat_map(mentions).collect());
                            let path = self.types.path(of.def_id);
                            if !INERT.iter().any(|prefix| path.starts_with(prefix)) {
                                bounded.extend(mentions(of.self_ty()));
                            }
                        }
                    }
                    ty::ClauseKind::Projection(predicate) => {
                        let Some(term) = predicate.term.as_type() else {
                            continue;
                        };
                        let of = predicate.projection_term;
                        let calls = tcx
                            .fn_trait_kind_from_def_id(of.trait_def_id(tcx))
                            .is_some();
                        let inputs: Vec<Ty<'tcx>> = if calls {
                            of.args.types().take(1).collect()
                        } else {
                            of.args.types().collect()
                        };
                        links.push(
                            inputs
                                .into_iter()
                                .flat_map(mentions)
                                .chain(mentions(term))
                                .collect(),
                        );
                    }
                    _ => {}
                }
            }
            loop {
                let before = reach.len();
                for link in &links {
                    if link.iter().any(|param| reach.contains(param)) {
                        reach.extend(link);
                    }
                }
                if reach.len() == before {
                    let plain = reach.iter().any(|param| bounded.contains(param));
                    return Reach {
                        params: reach,
                        plain,
                    };
                }
            }
        });
        self.reach.insert((id, output), answer.clone());
        answer
    }

    fn literal(
        &mut self,
        env: TypingEnv<'tcx>,
        constant: Const<'tcx>,
        ty: Ty<'tcx>,
    ) -> Option<String> {
        let tcx = self.tcx;
        if ty.is_integral() || ty.is_bool() || ty.is_char() {
            let value = constant.try_eval_scalar_int(tcx, env)?;
            return Some(match ty.kind() {
                ty::Int(_) => value.to_int(value.size()).to_string(),
                _ => value.to_uint(value.size()).to_string(),
            });
        }
        if ty.peel_refs().is_str() && matches!(ty.kind(), ty::Ref(_, inner, _) if inner.is_str()) {
            let value = constant.eval(tcx, env, rustc_span::DUMMY_SP).ok()?;
            let bytes = value.try_get_slice_bytes_for_diagnostics(tcx)?;
            return String::from_utf8(bytes.to_vec()).ok();
        }
        None
    }

    /// The value and the name of a constant operand.
    fn constants(
        &mut self,
        cx: &Cx<'_, 'tcx>,
        operand: &Operand<'tcx>,
        depth: usize,
    ) -> Vec<String> {
        if depth > 6 {
            return vec![];
        }
        match operand {
            Operand::Constant(constant) => {
                if let Const::Unevaluated(of, _) = constant.const_
                    && let Some(promoted) = of.promoted
                {
                    let Some(body) = cx.promoted.get(promoted.as_usize()) else {
                        return vec![];
                    };
                    let mut found = Vec::new();
                    for statement in body.basic_blocks.iter().flat_map(|data| &data.statements) {
                        if let StatementKind::Assign(assign) = &statement.kind
                            && let Rvalue::Use(operand @ Operand::Constant(_), _) = &assign.1
                        {
                            found.extend(self.constants(cx, operand, depth + 1));
                        }
                    }
                    return found;
                }
                let ty = constant.const_.ty();
                let mut found: Vec<String> = self
                    .literal(cx.env, constant.const_, ty)
                    .into_iter()
                    .collect();
                if let Const::Unevaluated(of, _) = constant.const_ {
                    found.push(self.types.path(of.def));
                }
                found
            }
            Operand::Copy(place) | Operand::Move(place) => {
                match cx.defs.get(&place.local).map(Vec::as_slice) {
                    Some([Def::Value(Rvalue::Use(operand, _) | Rvalue::Cast(_, operand, _))]) => {
                        self.constants(cx, operand, depth + 1)
                    }
                    Some([Def::Value(Rvalue::Ref(_, _, place) | Rvalue::CopyForDeref(place))]) => {
                        self.constants(cx, &Operand::Copy(*place), depth + 1)
                    }
                    _ => vec![],
                }
            }
            _ => vec![],
        }
    }

    fn value(&mut self, cx: &Cx<'_, 'tcx>, operand: &Operand<'tcx>, depth: usize) -> Expr {
        match operand {
            Operand::Copy(place) | Operand::Move(place) => self.read(cx, *place, depth),
            _ => match self.constants(cx, operand, 0).into_iter().next() {
                Some(value) => Expr::Const { value },
                None => Expr::Const {
                    value: format!("{operand:?}"),
                },
            },
        }
    }

    fn read(&mut self, cx: &Cx<'_, 'tcx>, place: Place<'tcx>, depth: usize) -> Expr {
        let mut base = self.expression(cx, place.local, depth);
        let mut ty = PlaceTy::from_ty(cx.body.local_decls[place.local].ty);
        for elem in place.projection {
            if let ProjectionElem::Field(i, _) = elem {
                match *ty.ty.kind() {
                    ty::Adt(adt, _) if self.types.is_own(adt.did()) => {
                        let node = self.field(
                            adt.did(),
                            ty.variant_index.unwrap_or(FIRST_VARIANT),
                            i.as_usize(),
                        );
                        base = Expr::Call {
                            path: self.facts.names[node][2..].to_owned(),
                            args: vec![base],
                        };
                    }
                    ty::Closure(..) | ty::Coroutine(..) => {
                        let name =
                            cx.body
                                .var_debug_info
                                .iter()
                                .find_map(|info| match info.value {
                                    mir::VarDebugInfoContents::Place(of)
                                        if of.local == place.local =>
                                    {
                                        let same = of.projection.iter().any(
                                            |e| matches!(e, ProjectionElem::Field(j, _) if j == i),
                                        );
                                        same.then(|| info.name.to_string())
                                    }
                                    _ => None,
                                });
                        base = Expr::Var {
                            name: name.unwrap_or_else(|| format!("captured {}", i.as_usize())),
                        };
                    }
                    _ => {}
                }
            }
            ty = ty.projection_ty(self.tcx, elem);
        }
        base
    }

    /// Rebuilds the expression a temporary was computed from.
    fn expression(&mut self, cx: &Cx<'_, 'tcx>, local: mir::Local, depth: usize) -> Expr {
        let name = || match cx.names.get(&local) {
            Some(name) => name.clone(),
            None if local.as_usize() <= cx.body.arg_count && local != mir::RETURN_PLACE => {
                format!("#{}", local.as_usize())
            }
            None => format!("_{}", local.as_usize()),
        };
        if depth > 40 || (1..=cx.body.arg_count).contains(&local.as_usize()) {
            let index = local.as_usize();
            return Expr::Var {
                name: if depth > 40 {
                    name()
                } else {
                    format!("#{index}")
                },
            };
        }
        let depth = depth + 1;
        match cx.defs.get(&local).map(Vec::as_slice) {
            Some([Def::Value(value)]) => match value {
                Rvalue::Use(operand, _) | Rvalue::Cast(_, operand, _) => {
                    self.value(cx, operand, depth)
                }
                Rvalue::Ref(_, _, place)
                | Rvalue::CopyForDeref(place)
                | Rvalue::RawPtr(_, place) => self.read(cx, *place, depth),
                Rvalue::BinaryOp(op, operands) => Expr::Binary {
                    name: format!("{op:?}").to_lowercase().replace("withoverflow", ""),
                    args: vec![
                        self.value(cx, &operands.0, depth),
                        self.value(cx, &operands.1, depth),
                    ],
                },
                Rvalue::UnaryOp(op, operand) => Expr::Binary {
                    name: format!("{op:?}").to_lowercase(),
                    args: vec![self.value(cx, operand, depth)],
                },
                Rvalue::Discriminant(place) => {
                    let ty = place.ty(cx.body, self.tcx).ty;
                    let ty = ty
                        .ty_adt_def()
                        .map_or_else(|| ty.to_string(), |adt| self.types.path(adt.did()));
                    Expr::Variant {
                        of: Box::new(self.read(cx, *place, depth)),
                        ty,
                    }
                }
                Rvalue::Aggregate(kind, operands)
                    if matches!(**kind, AggregateKind::Adt(..)) && operands.len() == 1 =>
                {
                    self.value(cx, &operands.raw[0], depth)
                }
                _ => Expr::Var { name: name() },
            },
            Some([Def::Call(func, args)]) => {
                let ty::FnDef(id, generics) = *func.ty(cx.body, self.tcx).kind() else {
                    return Expr::Var { name: name() };
                };
                let short = self.tcx.item_name(id).to_string();
                if TRANSPARENT.contains(&short.as_str())
                    && !args.is_empty()
                    && !self.types.is_own(id)
                {
                    return self.value(cx, &args[0].node, depth);
                }
                let values = args
                    .iter()
                    .map(|arg| self.value(cx, &arg.node, depth))
                    .collect();
                if self
                    .tcx
                    .trait_of_assoc(id)
                    .is_some_and(|of| self.types.path(of).starts_with("core::cmp::Partial"))
                {
                    return Expr::Binary {
                        name: short,
                        args: values,
                    };
                }
                let id = match self.resolve(cx, id, generics.skip_binder()) {
                    Target::Own(id, _) | Target::Closure(id) | Target::Foreign { id, .. } => id,
                    _ => id,
                };
                Expr::Call {
                    path: self.types.path(id),
                    args: values,
                }
            }
            _ => Expr::Var { name: name() },
        }
    }
}

/// Whether an argument can end up in a place with the given reach.
fn passes(reach: &Option<Reach>, input: &Slot<'_>, half: Option<Half>) -> bool {
    match (reach, input.declared) {
        (Some(reach), Some(declared)) => {
            mentions(declared).any(|param| reach.params.contains(&param))
                || (reach.plain && !parametric(declared))
        }
        // An outside function does not turn a success into an error, or the reverse.
        _ => input.half.is_none() || half.is_none() || input.half == half,
    }
}

fn mentions<'tcx>(ty: Ty<'tcx>) -> impl Iterator<Item = u32> + use<'tcx> {
    ty.walk().filter_map(|arg| match arg.as_type()?.kind() {
        ty::Param(param) => Some(param.index),
        _ => None,
    })
}

/// Whether every part of a type that can carry data is one of the function's type parameters.
fn parametric(ty: Ty<'_>) -> bool {
    match ty.kind() {
        ty::Param(_) | ty::Alias(..) | ty::Bool | ty::Never => true,
        ty::Adt(_, args) => args.types().next().is_some() && args.types().all(parametric),
        ty::Ref(_, ty, _) | ty::Slice(ty) | ty::Array(ty, _) => parametric(*ty),
        ty::Tuple(types) => types.iter().all(parametric),
        _ => false,
    }
}
