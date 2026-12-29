//! Compiles a Rust crate as usual and writes down what its code can do.
//!
//! Cargo runs this in place of `rustc` for workspace crates. For each function, before async
//! lowering, it records two graphs: which values can end up in which others, and which blocks can
//! run after which. `harmless.mjs` links the crates and hands both graphs to Lean.
//!
//! The value graph over-approximates. Fields are tracked per type rather than per object, and a
//! function outside the workspace may pass any argument to its result, unless its signature rules
//! that out. Three things are not tracked: yes/no answers, control dependence and `HANDLES`.
#![feature(rustc_private)]

extern crate rustc_abi;
extern crate rustc_driver;
extern crate rustc_hir;
extern crate rustc_interface;
extern crate rustc_middle;
extern crate rustc_span;

mod facts;
mod flow;
mod types;

use rustc_driver::{Callbacks, Compilation};
use rustc_middle::ty::TyCtxt;
use std::{collections::HashSet, env, path::PathBuf, process::Command};

struct Extract {
    out: PathBuf,
    workspace: HashSet<String>,
}

impl Callbacks for Extract {
    fn after_expansion<'tcx>(
        &mut self,
        _: &rustc_interface::interface::Compiler,
        tcx: TyCtxt<'tcx>,
    ) -> Compilation {
        let facts = flow::extract(tcx, &self.workspace);
        let name = format!(
            "{}-{:x}.json",
            facts.krate,
            tcx.stable_crate_id(rustc_hir::def_id::LOCAL_CRATE).as_u64()
        );
        std::fs::write(self.out.join(name), serde_json::to_vec(&facts).unwrap())
            .expect("cannot write the extracted facts");
        Compilation::Continue
    }
}

fn main() {
    let args: Vec<String> = env::args().skip(1).collect();
    let after = |flag: &str| {
        args.iter()
            .position(|a| a == flag)
            .and_then(|i| args.get(i + 1))
    };
    let out = env::var_os("HARMLESS_OUT");
    let skip = after("--crate-name").is_none_or(|name| name.starts_with("build_script_"))
        || after("--crate-type").is_some_and(|kind| kind == "proc-macro")
        || args.iter().any(|a| a.starts_with("--print"));
    let (Some(out), false) = (out, skip) else {
        let status = Command::new(&args[0])
            .args(&args[1..])
            .status()
            .expect("cannot run rustc");
        std::process::exit(status.code().unwrap_or(1));
    };
    let workspace = env::var("HARMLESS_WORKSPACE")
        .expect("HARMLESS_WORKSPACE lists the workspace crates")
        .split(',')
        .map(str::to_owned)
        .collect();
    rustc_driver::install_ice_hook(
        "https://github.com/bob-collective/provably-harmless/issues",
        |_| (),
    );
    rustc_driver::compiler_entrypoint(
        &args,
        &mut Extract {
            out: out.into(),
            workspace,
        },
    );
}
