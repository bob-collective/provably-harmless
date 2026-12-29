use serde::Serialize;
use std::collections::{HashMap, HashSet};

/// Why one value can end up in another. Traces prefer the lowest.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum Why {
    /// Assigned, passed or returned.
    Direct = 0,
    /// Passed through a function outside the workspace.
    External = 1,
    /// Carried inside a value of some type.
    Within = 2,
    /// One of several implementations a dynamic call could reach.
    Dynamic = 3,
    /// An outside function's error might repeat what the function was given.
    Echo = 4,
    /// Used by an outside function to build a workspace value, which part is unknown.
    Rebuilt = 5,
}

#[derive(Serialize)]
pub struct Call {
    pub node: usize,
    pub block: usize,
    pub callee: usize,
    /// Constant arguments: a string, a number or the path of a named constant.
    pub consts: Vec<String>,
    /// Types from outside the workspace carried by the arguments.
    pub types: Vec<usize>,
    pub macros: Vec<String>,
    pub at: usize,
    pub within: usize,
}

#[derive(Serialize)]
pub struct Function {
    pub path: usize,
    pub entry: usize,
    pub at: usize,
}

#[derive(Serialize)]
#[serde(tag = "op", rename_all = "lowercase")]
pub enum Expr {
    Const {
        value: String,
    },
    Var {
        name: String,
    },
    Call {
        path: String,
        args: Vec<Expr>,
    },
    Binary {
        name: String,
        args: Vec<Expr>,
    },
    /// The variant a value has.
    Variant {
        of: Box<Expr>,
        ty: String,
    },
}

#[derive(Serialize)]
pub struct Branch {
    pub block: usize,
    pub test: Expr,
    /// (value, block). The last entry is the default when its value is empty.
    pub arms: Vec<(String, usize)>,
    pub at: usize,
    pub within: usize,
}

/// A side-effect-free function of numbers: a single expression over its parameters.
#[derive(Serialize)]
pub struct Formula {
    pub path: String,
    pub body: Expr,
}

#[derive(Serialize)]
pub struct Field {
    pub ty: String,
    pub name: String,
    pub node: usize,
    pub shape: String,
    /// Types from outside the workspace held by the field.
    pub types: Vec<String>,
}

#[derive(Default, Serialize)]
pub struct Facts {
    pub krate: String,
    pub names: Vec<String>,
    pub flows: Vec<(usize, usize, u8, usize)>,
    pub steps: Vec<(usize, usize)>,
    pub calls: Vec<Call>,
    pub functions: Vec<Function>,
    pub branches: Vec<Branch>,
    pub formulas: Vec<Formula>,
    pub fields: Vec<Field>,
    pub constants: Vec<(String, String)>,
    #[serde(skip)]
    index: HashMap<String, usize>,
    #[serde(skip)]
    seen: HashSet<(usize, usize, u8)>,
    #[serde(skip)]
    stepped: HashSet<(usize, usize)>,
}

impl Facts {
    pub fn name(&mut self, name: String) -> usize {
        if let Some(&i) = self.index.get(&name) {
            return i;
        }
        self.names.push(name.clone());
        self.index.insert(name, self.names.len() - 1);
        self.names.len() - 1
    }

    pub fn flow(&mut self, from: usize, to: usize, why: Why, at: usize) {
        if from != to && self.seen.insert((from, to, why as u8)) {
            self.flows.push((from, to, why as u8, at));
        }
    }

    pub fn step(&mut self, from: usize, to: usize) {
        if self.stepped.insert((from, to)) {
            self.steps.push((from, to));
        }
    }
}
