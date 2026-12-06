//! The cfg's substitutions checked as TLC checks them while it reads the cfg: against the
//! names each module's scope holds, as the spec writes them, before any substitution is
//! applied, so no rewrite the generator makes to apply one can hide a substitution TLC refuses

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use warpspec_syntax::lower::{Decl, Module, THEOREM_STATEMENT, canonical_name, spelling};

use crate::cfg;

/// What a name in a module's scope is
#[derive(Clone, Copy, Debug, PartialEq)]
enum Kind {
    Definition,
    Constant,
    Variable,
}

/// Where the declaration a name of a scope stands for is held, which a scoped `<-` overrides
/// for every module that reaches that same declaration
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Node {
    /// Written in this module, which every module extending it shares
    Written(String),
    /// Copied into module `by` by its bare INSTANCE, which a module extending `by` shares
    Copied {
        /// The module whose bare INSTANCE made the copy
        by: String,
        /// The module that wrote what was copied
        from: String,
    },
}

/// A declaration of the spec's modules: the name it is declared by and where that
/// declaration is held. Two overrides of the cfg reach one declaration only where both name
/// and place agree, so `A <-[M] R` and `B <-[M] S` are overrides of two
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeclId {
    /// The name the declaring module gives it, an operator symbol by its lowered spelling
    pub name: String,
    /// Where it is held
    pub at: Node,
}

/// A name in a module's scope
#[derive(Clone, Debug)]
struct Sym {
    kind: Kind,
    arity: usize,
    /// Defined by a standard module, which TLC implements in Java: TLC takes such an
    /// operator on the right of `<-` whatever its arity
    standard: bool,
    /// LOCAL to the module whose scope holds it, by its own LOCAL or a LOCAL INSTANCE, so
    /// no module extending or instantiating that one sees it
    local: bool,
    node: Node,
    /// The body the declaration has, which a scoped override sets: its own where it is
    /// written or a substituting bare INSTANCE wrapped it, else the body it copied
    body: Node,
}

/// The names a module sees, by name
type Scope = Rc<HashMap<String, Sym>>;

/// The modules the spec loads, as each was written, and the scopes they make
pub struct Scopes<'a> {
    user: &'a HashMap<String, Result<Module, String>>,
    /// Unlowered `STANDARD` modules with whether TLC overrides their operators in Java
    standard: &'a HashMap<String, (Module, bool)>,
    root: Scope,
    /// Each module's scope once built, so a module many EXTENDS paths reach is scoped once
    scopes: RefCell<HashMap<String, Option<Scope>>>,
}

impl<'a> Scopes<'a> {
    /// The scopes of the modules `user` and `standard` hold, the root being `root`
    pub fn new(
        user: &'a HashMap<String, Result<Module, String>>,
        standard: &'a HashMap<String, (Module, bool)>,
        root: &str,
    ) -> Self {
        let mut s = Self {
            user,
            standard,
            root: Rc::default(),
            scopes: RefCell::default(),
        };
        s.root = s.scope(root).unwrap_or_default();
        s
    }

    fn module(&self, m: &str) -> Option<(&'a Module, bool)> {
        match self.user.get(m) {
            Some(Ok(md)) => Some((md, false)),
            _ => self.standard.get(m).map(|(md, java)| (md, *java)),
        }
    }

    /// The names module `m` sees: its own, then those its EXTENDS and bare INSTANCEs bring
    /// in, less what those modules make LOCAL
    fn scope(&self, m: &str) -> Option<Scope> {
        if let Some(s) = self.scopes.borrow().get(m) {
            return s.clone();
        }
        let s = self.build_scope(m).map(Rc::new);
        self.scopes.borrow_mut().insert(m.to_string(), s.clone());
        s
    }

    fn build_scope(&self, m: &str) -> Option<HashMap<String, Sym>> {
        let (md, standard) = self.module(m)?;
        let mut out = HashMap::new();
        let take = |out: &mut HashMap<String, Sym>, from: &str, copy: Option<bool>| {
            let Some(scope) = self.scope(from) else {
                return;
            };
            let substitutes = scope.values().any(|s| s.kind != Kind::Definition);
            for (n, sym) in scope.iter() {
                let mut sym = sym.clone();
                if sym.local {
                    continue;
                }
                if let Some(local) = copy {
                    // a bare INSTANCE substitutes its constants and variables
                    if sym.kind != Kind::Definition {
                        continue;
                    }
                    let origin = match &sym.node {
                        Node::Written(w) | Node::Copied { from: w, .. } => w.clone(),
                    };
                    let body_owner = match &sym.body {
                        Node::Written(w) | Node::Copied { by: w, .. } => w.as_str(),
                    };
                    // SANY wraps the copied body in a SubstInNode only where the instance
                    // substitutes and the body's owning module has constants or variables;
                    // a non-local bare INSTANCE that does not wrap keeps the original OpDefNode,
                    // while a LOCAL or wrapping bare INSTANCE creates a new declaration
                    let wraps = substitutes
                        && self
                            .scope(body_owner)
                            .is_some_and(|sc| sc.values().any(|s| s.kind != Kind::Definition));
                    if wraps || local {
                        sym.node = Node::Copied {
                            by: m.to_string(),
                            from: origin,
                        };
                    }
                    if wraps {
                        sym.body = sym.node.clone();
                    }
                    sym.local = local;
                }
                out.entry(n.clone()).or_insert(sym);
            }
        };
        for e in &md.extends {
            take(&mut out, e, None);
        }
        for d in &md.decls {
            if let Decl::Instance {
                name,
                module,
                local,
            } = d
                && name.is_empty()
            {
                take(&mut out, module, Some(*local));
            }
        }
        let local = locals(md);
        let mut own = |n: &str, kind, arity| {
            out.insert(
                n.to_string(),
                Sym {
                    kind,
                    arity,
                    standard,
                    local: local.contains(n),
                    node: Node::Written(m.to_string()),
                    body: Node::Written(m.to_string()),
                },
            );
        };
        for d in &md.defs {
            let n = d.name.strip_suffix(THEOREM_STATEMENT).unwrap_or(&d.name);
            own(n, Kind::Definition, d.params.len());
        }
        for c in &md.constants {
            own(
                c,
                Kind::Constant,
                md.constant_arity.get(c).copied().unwrap_or(0),
            );
        }
        for v in &md.variables {
            own(v, Kind::Variable, 0);
        }
        Some(out)
    }

    /// Checks the cfg's substitutions as TLC does, in the cfg's order: a module-scoped one
    /// names a module the spec loads and a name that module's scope holds, every left-hand
    /// side is a constant or definition, every right-hand side a definition or constant of
    /// the root module's scope, no name is replaced and also a replacement, and a replacement
    /// the spec defines takes as many arguments as what it replaces. Gives TLC's message
    pub fn check(&self, cfg: &cfg::Base) -> Result<(), String> {
        let unscoped = cfg.substitutions.iter().map(|(x, y)| (None, x, y));
        let scoped = cfg
            .scoped_substitutions
            .iter()
            .map(|(m, x, y)| (Some(m.as_str()), x, y));
        let all: Vec<_> = unscoped.chain(scoped).collect();
        // TLC refuses a replacement it also replaces within one table: the unscoped one, or
        // one module's scoped one
        let replaced: HashSet<(Option<&str>, &str)> =
            all.iter().map(|(m, x, _)| (*m, x.as_str())).collect();
        for &(m, x, y) in &all {
            let held;
            let scope = match m {
                None => &self.root,
                Some(m) => {
                    held = self.scope(m).ok_or_else(|| {
                        format!(
                            "the cfg replaces {x} in {m}, which the spec does not load, and TLC refuses that (\"the module name {m} is not a module in the specification\")"
                        )
                    })?;
                    &held
                }
            };
            // TLC overrides only the definitions a module-scoped one names
            let lhs = lookup(scope, x).filter(|s| match m {
                None => s.kind != Kind::Variable,
                Some(_) => s.kind == Kind::Definition,
            });
            let Some(lhs) = lhs else {
                let place = match m {
                    None => "whose scope neither declares nor defines it".to_string(),
                    Some(m) => format!("in {m}, whose scope defines no such operator"),
                };
                return Err(format!(
                    "the cfg substitutes for {x} {place}, and TLC refuses that (\"the identifier {x} does not appear in the specification\")"
                ));
            };
            if replaced.contains(&(m, y.as_str())) {
                return Err(format!(
                    "the cfg substitutes {y} for a name and a name for {y}, which TLC refuses (\"the identifier {y} appears on the right-hand side of a <- after already appearing on the left-hand side of one\")"
                ));
            }
            let rhs = match lookup(&self.root, y) {
                Some(s) if s.kind == Kind::Variable => {
                    return Err(format!(
                        "the cfg substitutes the variable {y} for {x}, which TLC refuses as undefined (\"substitutes for {x} with the undefined identifier {y}\")"
                    ));
                }
                Some(s) => s,
                // the built-in constants, which TLC takes as definitions
                None if matches!(y.as_str(), "TRUE" | "FALSE" | "BOOLEAN" | "STRING") => continue,
                None => {
                    return Err(format!(
                        "the cfg substitutes {y}, which the root module's scope does not define, for {x}, and TLC refuses that (\"substitutes for {x} with the undefined identifier {y}\")"
                    ));
                }
            };
            // TLC holds the cfg's value of y in its place, which it checks no arity of
            let valued = cfg.constants.iter().any(|(c, _)| c == y);
            if !rhs.standard && !valued && rhs.arity != lhs.arity {
                return Err(format!(
                    "the cfg substitutes {y} for {x}, which take different numbers of arguments, and TLC refuses that (\"substitutes for {x} with {y} of different number of arguments\")"
                ));
            }
        }
        Ok(())
    }
}

impl Scopes<'_> {
    /// Whether the root module's scope holds a definition `n`, which a cfg value replaces as
    /// TLC does: a LOCAL definition of a module the root extends is out of its reach
    pub fn root_defines(&self, n: &str) -> bool {
        lookup(&self.root, n).is_some_and(|s| s.kind == Kind::Definition)
    }

    /// Definitions in the root module's scope written in an unlowered non-Java module (such as
    /// `TLAPS` or `Reals`), mapped to the owning module name
    pub fn skipped_root_defs(&self) -> HashMap<String, String> {
        self.root
            .iter()
            .filter(|(_, sym)| sym.kind == Kind::Definition && !sym.standard)
            .filter_map(|(name, sym)| {
                let origin = match &sym.node {
                    Node::Written(m) | Node::Copied { from: m, .. } => m,
                };
                self.standard
                    .get(origin)
                    .is_some_and(|(_, java)| !java)
                    .then(|| (name.clone(), origin.clone()))
            })
            .collect()
    }

    /// The first operator the cfg names that only a LOCAL definition of a module the root
    /// extends defines, which TLC cannot find ("specified in the configuration file is not
    /// defined in the specification"), with what the cfg names it as
    pub fn hidden(&self, cfg: &cfg::Base) -> Option<(&'static str, String)> {
        let named: [(&'static str, &[String]); 11] = [
            ("SPECIFICATION", cfg.spec.as_slice()),
            ("INIT", cfg.init.as_slice()),
            ("NEXT", cfg.next.as_slice()),
            ("INVARIANT", &cfg.invariants),
            ("PROPERTY", &cfg.properties),
            ("CONSTRAINT", &cfg.constraints),
            ("ACTION_CONSTRAINT", &cfg.action_constraints),
            ("SYMMETRY", cfg.symmetry.as_slice()),
            ("VIEW", cfg.view.as_slice()),
            ("ALIAS", cfg.alias.as_slice()),
            ("POSTCONDITION", &cfg.postconditions),
        ];
        let mut all = named
            .into_iter()
            .flat_map(|(what, ns)| ns.iter().map(move |n| (what, n)));
        all.find_map(|(what, n)| {
            let local = self.user.keys().any(|m| {
                self.scope(m)
                    .is_some_and(|s| s.get(n).is_some_and(|sym| sym.local))
            });
            (local && !self.root.contains_key(n)).then(|| (what, n.clone()))
        })
    }

    /// How many arguments the declaration `x` names takes in module `m`'s scope, the root
    /// module's when `m` is none
    pub fn arity(&self, m: Option<&str>, x: &str) -> Option<usize> {
        match m {
            None => lookup(&self.root, x).map(|s| s.arity),
            Some(m) => lookup(&*self.scope(m)?, x).map(|s| s.arity),
        }
    }

    /// Whether `m` is a standard module the spec does not shadow, whose operators TLC
    /// implements in Java whatever the module's definitions say
    pub fn standard_module(&self, m: &str) -> bool {
        self.module(m).is_some_and(|(_, standard)| standard)
    }

    /// The declaration `x` names in module `m`'s scope, which `x <-[m] y` overrides
    pub fn node(&self, m: &str, x: &str) -> Option<DeclId> {
        let scope = self.scope(m)?;
        decl(&scope, x)
    }

    /// The body the definition `x` names in module `m`'s scope has, which `x <-[m] y` and
    /// `x = [m]v` set: shared with every declaration copying it, and wrapped apart by a
    /// substituting bare INSTANCE
    pub fn body(&self, m: &str, x: &str) -> Option<DeclId> {
        let scope = self.scope(m)?;
        entry(&scope, x)
            .filter(|(_, s)| s.kind == Kind::Definition)
            .map(|(n, s)| DeclId {
                name: n.clone(),
                at: s.body.clone(),
            })
    }

    /// Whether module `a` reads module `b`, through EXTENDS and INSTANCE at any depth: SANY
    /// finishes `b` first, so TLC applies a cfg override scoped to `a` after one scoped to `b`
    pub fn reads(&self, a: &str, b: &str) -> bool {
        let mut seen = HashSet::new();
        let mut stack = vec![a.to_string()];
        while let Some(m) = stack.pop() {
            let Some((md, _)) = self.module(&m) else {
                continue;
            };
            for n in md
                .extends
                .iter()
                .chain(md.instances.iter().map(|i| &i.module))
            {
                if n == b {
                    return true;
                }
                if seen.insert(n.clone()) {
                    stack.push(n.clone());
                }
            }
        }
        false
    }

    /// The definition `x` names in the root module's scope, which a cfg value for x replaces
    pub fn root_node(&self, x: &str) -> Option<DeclId> {
        decl(&self.root, x)
    }

    /// The spec's modules whose scope reads the body `body` for `body.name`, excluding those
    /// whose declaration matches `shadowed` (such as the root declaration when an unscoped cfg
    /// override sits on it, which TLC's lookup reads before the body)
    pub fn sharing_body(&self, body: &DeclId, shadowed: Option<&DeclId>) -> HashSet<String> {
        self.user
            .keys()
            .filter(|m| {
                self.body(m, &body.name).as_ref() == Some(body)
                    && shadowed.is_none_or(|s| self.node(m, &body.name).as_ref() != Some(s))
            })
            .cloned()
            .collect()
    }
}

/// The names `md` declares or defines LOCAL
fn locals(md: &Module) -> HashSet<String> {
    md.decls
        .iter()
        .filter_map(|d| match d {
            Decl::Sym {
                name, local: true, ..
            } => Some(name.clone()),
            _ => None,
        })
        .collect()
}

/// The cfg's name `x` in `scope`, an operator symbol by the spelling the lowered modules give it
fn lookup<'s>(scope: &'s HashMap<String, Sym>, x: &str) -> Option<&'s Sym> {
    entry(scope, x).map(|(_, s)| s)
}

/// The name `x` is held by in `scope`, and what it names there
fn entry<'s>(scope: &'s HashMap<String, Sym>, x: &str) -> Option<(&'s String, &'s Sym)> {
    scope.get_key_value(x).or_else(|| {
        canonical_name(x)
            .and_then(spelling)
            .and_then(|l| scope.get_key_value(l))
    })
}

/// The declaration of the definition `x` names in `scope`
fn decl(scope: &HashMap<String, Sym>, x: &str) -> Option<DeclId> {
    entry(scope, x)
        .filter(|(_, s)| s.kind == Kind::Definition)
        .map(|(n, s)| DeclId {
            name: n.clone(),
            at: s.node.clone(),
        })
}
