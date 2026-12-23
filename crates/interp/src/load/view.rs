//! What TLC's `-view` prints for a tuple the VIEW gives: `OpApplNode.toString(IValue)` names
//! each element by a constant or variable the VIEW reads, where there are as many of both

use std::collections::{BTreeSet, HashSet};
use std::rc::Rc;

use warpspec_syntax::lower::{self, Ast, Bound, Def};

use super::Loader;

/// The cfg's VIEW as `-view` prints a state by it
#[derive(Debug)]
pub(crate) struct ViewTrace {
    /// The name the cfg gives the VIEW
    pub(crate) name: String,
    pub(crate) labels: ViewLabels,
    /// Whether `-difftrace` prints the states it does not show whole by the variables that
    /// changed
    pub(crate) diff: bool,
}

/// The names a VIEW's tuple prints its elements by, where it has as many elements
#[derive(Debug, PartialEq, Eq)]
pub(crate) enum ViewLabels {
    /// None: the VIEW's body is no operator application, such as a LET, so SANY prints any
    /// value as itself
    Bare,
    /// The constant it reads, if any, then its variables as the spec declares them
    Named(Vec<String>),
    /// It reads several constants, of which TLC keeps the first its hash set gives
    Constants {
        constants: Vec<String>,
        /// How many constants and variables it reads
        reads: usize,
    },
}

/// The names bound around an expression, each a value or a LET definition
type Scope<'a> = Option<Rc<Binding<'a>>>;

struct Binding<'a> {
    name: &'a str,
    /// The LET definition, with the scope its body is read in
    def: Option<(&'a Def, Scope<'a>)>,
    up: Scope<'a>,
}

fn bind<'a>(up: &Scope<'a>, name: &'a str, def: Option<(&'a Def, Scope<'a>)>) -> Scope<'a> {
    Some(Rc::new(Binding {
        name,
        def,
        up: up.clone(),
    }))
}

fn values<'a>(up: &Scope<'a>, names: impl IntoIterator<Item = &'a String>) -> Scope<'a> {
    names.into_iter().fold(up.clone(), |s, n| bind(&s, n, None))
}

/// The constants and variables an expression reads as SANY counts them
/// (`LevelNode.getAllParams`): through each definition it applies and in every argument, read
/// or not, but not in a LET definition nothing applies
struct Reads<'a, 'l> {
    loader: &'a Loader<'l>,
    constants: &'a HashSet<&'a str>,
    seen: HashSet<*const Ast>,
    found_constants: BTreeSet<&'a str>,
    variables: BTreeSet<u32>,
}

impl<'a> Reads<'a, '_> {
    fn name(&mut self, n: &'a str, scope: &Scope<'a>) {
        let mut at = scope;
        while let Some(b) = at {
            if b.name == n {
                if let Some((d, home)) = &b.def
                    && self.seen.insert(&raw const d.body)
                {
                    // a definition reads itself only when recursive, where it was seen
                    self.visit(&d.body, &values(home, &d.params));
                }
                return;
            }
            at = &b.up;
        }
        if let Some(v) = self.loader.vars.get(n) {
            self.variables.insert(*v);
        } else if self.constants.contains(n) {
            self.found_constants.insert(n);
        } else if let Some(id) = self.loader.index.get(n) {
            let d = &self.loader.defs[id.index()];
            if self.seen.insert(&raw const d.body) {
                self.visit(&d.body, &values(&None, &d.params));
            }
        }
    }

    fn bounds(&mut self, bounds: &'a [Bound], scope: &Scope<'a>) -> Scope<'a> {
        for b in bounds {
            self.visit(&b.set, scope);
        }
        values(scope, bounds.iter().flat_map(|b| &b.names))
    }

    fn visit(&mut self, a: &'a Ast, scope: &Scope<'a>) {
        match a {
            Ast::Ident(n) => self.name(n.as_str(), scope),
            Ast::Apply(n, args) => {
                self.name(n.as_str(), scope);
                for x in args {
                    self.visit(x, scope);
                }
            }
            Ast::Let(defs, body) => {
                let inner = defs.iter().fold(scope.clone(), |s, d| {
                    let home = match d.in_recursive {
                        true => bind(&s, &d.name, None),
                        false => s.clone(),
                    };
                    bind(&s, &d.name, Some((d.as_ref(), home)))
                });
                self.visit(body, &inner);
            }
            Ast::Lambda(ps, body) => self.visit(body, &values(scope, ps)),
            Ast::Quant(_, bs, body) | Ast::FuncCons(bs, body) | Ast::SetMap(body, bs) => {
                let inner = self.bounds(bs, scope);
                self.visit(body, &inner);
            }
            Ast::Choose(b, body) | Ast::SetFilter(b, body) => {
                let inner = self.bounds(std::slice::from_ref(&**b), scope);
                self.visit(body, &inner);
            }
            _ => {
                for x in lower::children(a) {
                    self.visit(x, scope);
                }
            }
        }
    }
}

/// How TLC names the elements of a tuple the VIEW, the definition `id`, gives
pub(super) fn labels(loader: &Loader<'_>, id: usize) -> ViewLabels {
    let body = &loader.defs[id].body;
    // SANY wraps the body an INSTANCE copies in a node of its own
    let bare = loader.copied[id]
        || matches!(
            body,
            Ast::Let(..) | Ast::LetInstance(..) | Ast::Label(_) | Ast::Num(_) | Ast::Str(_)
        );
    if bare {
        return ViewLabels::Bare;
    }

    let constants = loader
        .modules
        .iter()
        .flat_map(|m| m.constants.iter().map(String::as_str))
        .collect();
    let mut reads = Reads {
        loader,
        constants: &constants,
        seen: HashSet::new(),
        found_constants: BTreeSet::new(),
        variables: BTreeSet::new(),
    };
    reads.visit(body, &None);

    let variables = (reads.variables.iter()).map(|&v| loader.var_names[v as usize].clone());
    match reads.found_constants.len() {
        0 | 1 => ViewLabels::Named(
            (reads.found_constants.iter().map(|c| c.to_string()))
                .chain(variables)
                .collect(),
        ),
        // in the order the modules declare them, not the spelling's
        n => ViewLabels::Constants {
            constants: loader
                .modules
                .iter()
                .flat_map(|m| &m.constants)
                .filter(|c| reads.found_constants.contains(c.as_str()))
                .cloned()
                .collect(),
            reads: n + variables.count(),
        },
    }
}
