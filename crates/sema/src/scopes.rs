//! SANY lexical scope resolution across `EXTENDS`, `LOCAL`, and bare `INSTANCE` copies.
//!
//! The one answer, for cfg binding and for the resolver that gives every engine its program, to
//! which declaration a name resolves to in each module's scope,
//! which bare `INSTANCE` copies wrap their body in a `SubstInNode`, and how `.cfg` overrides
//! check against and bind to declarations.

mod parameters;

pub use parameters::{
    StartupOrder, StartupTurn, local_names, parameterized, parameterized_with, sany_levels,
};

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;
use warpspec_syntax::lower::{Decl, Module, THEOREM_STATEMENT, canonical_name, spelling};

/// What a name in a module's scope is.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SymKind {
    Definition,
    Constant,
    Variable,
}

/// Where the declaration a name of a scope stands for is held, which a scoped `<-` or `=`
/// overrides for every module that reaches that same declaration.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Node {
    /// Written in this module, which every module extending it shares.
    Written(String),
    /// Copied into module `by` by its bare INSTANCE, which a module extending `by` shares.
    Copied {
        /// The module whose bare INSTANCE made the copy.
        by: String,
        /// The module that wrote what was copied.
        from: String,
    },
}

impl Node {
    /// The module that originally wrote this declaration.
    pub fn origin_module(&self) -> &str {
        match self {
            Node::Written(m) | Node::Copied { from: m, .. } => m.as_str(),
        }
    }

    /// The module that owns this declaration node (the writer for [`Node::Written`], or the
    /// instantiating module for [`Node::Copied`]).
    pub fn owner_module(&self) -> &str {
        match self {
            Node::Written(m) | Node::Copied { by: m, .. } => m.as_str(),
        }
    }
}

/// A declaration of the spec's modules: the name it is declared by and where that declaration
/// is held. Two overrides of the cfg reach one declaration only where both name and place
/// agree, so `A <-[M] R` and `B <-[M] S` are overrides of two distinct declarations.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct DeclId {
    /// The name the declaring module gives it, an operator symbol by its lowered spelling.
    pub name: String,
    /// Where it is held.
    pub at: Node,
}

/// A name in a module's lexical scope.
#[derive(Clone, Debug)]
pub struct Sym {
    pub kind: SymKind,
    pub arity: usize,
    /// Defined by a standard module that TLC implements in Java: TLC takes such an operator on
    /// the right of `<-` whatever its arity.
    pub standard: bool,
    /// `LOCAL` to the module whose scope holds it, by its own `LOCAL` or a `LOCAL INSTANCE`,
    /// so no module extending or instantiating that one sees it.
    pub local: bool,
    /// The declaration node this name resolves to.
    pub node: Node,
    /// The body the declaration has, which a scoped override sets: its own where it is written
    /// or a substituting bare INSTANCE wrapped it, else the body it copied.
    pub body: Node,
    /// Full body-wrapper chain from outermost [`Node`] (equal to `body`) down to the inner
    /// written body, preserving every intermediate substituting bare `INSTANCE` wrapper.
    pub body_layers: Vec<Node>,
}

/// The names a module sees, by name.
pub type Scope = Rc<HashMap<String, Sym>>;

/// Qualified named-instance operators in a module's scope: maps `"I!op"` / `"I!J!op"` to
/// `(canonical_unqualified_op_name, Sym)`.
type QualifiedScope = Rc<HashMap<String, (String, Sym)>>;

/// The modules the spec loads, as each was written, and the SANY lexical scopes they make.
pub struct Scopes<'a> {
    user: &'a HashMap<String, Result<Module, String>>,
    /// Unlowered `STANDARD` modules with whether TLC overrides their operators in Java.
    standard: &'a HashMap<String, (Module, bool)>,
    root_name: String,
    root: Scope,
    /// Each module's scope once built, so a module many EXTENDS paths reach is scoped once.
    scopes: RefCell<HashMap<String, Option<Scope>>>,
    /// Each module's qualified (`I!Op`, `I!J!Op`) definitions from top-level named `INSTANCE`s,
    /// built in SANY declaration order (`EXTENDS` then `md.decls`, never hoisted `LET` instances).
    qualified: RefCell<HashMap<String, Option<QualifiedScope>>>,
}

impl<'a> Scopes<'a> {
    /// Builds the scopes of the modules `user` and `standard` hold, with root module `root`.
    pub fn new(
        user: &'a HashMap<String, Result<Module, String>>,
        standard: &'a HashMap<String, (Module, bool)>,
        root: &str,
    ) -> Self {
        let mut s = Self {
            user,
            standard,
            root_name: root.to_string(),
            root: Rc::default(),
            scopes: RefCell::default(),
            qualified: RefCell::default(),
        };
        s.root = s.scope(root).unwrap_or_default();
        s
    }

    /// The root module's name.
    pub fn root_name(&self) -> &str {
        &self.root_name
    }

    fn module(&self, m: &str) -> Option<(&'a Module, bool)> {
        match self.user.get(m) {
            Some(Ok(md)) => Some((md, false)),
            _ => self.standard.get(m).map(|(md, java)| (md, *java)),
        }
    }

    /// Resolve a reference to its lowered operator spelling and lexical declaration
    pub fn resolve_name(&self, module: &str, name: &str) -> Option<(String, Sym)> {
        if name.contains('!')
            && let Some(found) = self.resolve_qualified(module, name)
        {
            return Some(found);
        }
        let scope = self.scope(module)?;
        entry(&scope, name).map(|(n, s)| (n.clone(), s.clone()))
    }

    /// Resolves a qualified operator name (`I!Op` or nested `I!J!Op`, including operator symbols
    /// like `I!\leq` or `I!!!`) in module `m`'s scope, built in exact SANY declaration order
    /// from `EXTENDS` and top-level `Decl::Instance` units (never hoisted `LET` instances, never
    /// exporting `CONSTANT`/`VARIABLE` declarations, and honoring `LOCAL` shadowing/hiding).
    /// Returns `(canonical_unqualified_op_name, Sym)`.
    pub fn resolve_qualified(&self, m: &str, name: &str) -> Option<(String, Sym)> {
        let scope = self.qualified_scope(m)?;
        if let Some(found) = scope.get(name) {
            return Some(found.clone());
        }
        // Normalize the terminal operator symbol spelling (e.g. `I!\leq` -> `I!<=`) without
        // mis-splitting `!!` by checking every `!` boundary whose suffix is a canonical symbol.
        for (idx, _) in name.match_indices('!') {
            let prefix = &name[..idx];
            let suffix = &name[idx + 1..];
            if prefix.is_empty() || suffix.is_empty() {
                continue;
            }
            if let Some(spelled) = canonical_name(suffix).and_then(spelling) {
                let normalized = format!("{prefix}!{spelled}");
                if let Some(found) = scope.get(&normalized) {
                    return Some(found.clone());
                }
            }
        }
        None
    }

    /// Resolves `name` in module `m`'s scope with operator-spelling normalization (`\leq` -> `<=`).
    pub fn resolve_symbol(&self, m: &str, name: &str) -> Option<Sym> {
        let scope = self.scope(m)?;
        lookup(&scope, name).cloned()
    }

    fn qualified_scope(&self, m: &str) -> Option<QualifiedScope> {
        if let Some(s) = self.qualified.borrow().get(m) {
            return s.clone();
        }
        // Sentinel `None` prevents infinite recursion if a nested module shares a bare name with
        // an outer file that instantiates its carrier.
        self.qualified.borrow_mut().insert(m.to_string(), None);
        let s = self.build_qualified_scope(m).map(Rc::new);
        self.qualified.borrow_mut().insert(m.to_string(), s.clone());
        s
    }

    fn build_qualified_scope(&self, m: &str) -> Option<HashMap<String, (String, Sym)>> {
        let (md, _) = self.module(m)?;
        let mut out: HashMap<String, (String, Sym)> = HashMap::new();
        // 1. Inherit exported qualified operators from EXTENDS in declared order.
        for e in &md.extends {
            let Some(q) = self.qualified_scope(e) else {
                continue;
            };
            for (k, (op, sym)) in q.iter() {
                if !sym.local {
                    out.entry(k.clone())
                        .or_insert_with(|| (op.clone(), sym.clone()));
                }
            }
        }
        // 2. Process top-level `Decl::Instance` units in source order (excludes `LET` instances).
        for d in &md.decls {
            let Decl::Instance {
                name,
                module,
                local,
            } = d
            else {
                continue;
            };
            if name.is_empty() {
                // Bare INSTANCE imports exported qualified operators from `module`.
                let Some(q) = self.qualified_scope(module) else {
                    continue;
                };
                for (k, (op, sym)) in q.iter() {
                    if !sym.local {
                        let mut sym = sym.clone();
                        sym.local = *local;
                        out.entry(k.clone()).or_insert((op.clone(), sym));
                    }
                }
            } else {
                // Named INSTANCE `I == INSTANCE M` (or `I(p1, ..) == INSTANCE M`) exports `I!op`
                // for every non-local `SymKind::Definition` in `M` and `I!J!op` for every
                // non-local qualified definition in `M`, adding the instance's own parameter
                // count to each exported operator's arity. `or_insert` keeps the first binding
                // in SANY order (even if `LOCAL`, preventing a later non-local duplicate from
                // leaking out).
                let inst_params = md
                    .instances
                    .iter()
                    .find(|i| i.name == *name && i.module == *module && i.local == *local)
                    .map_or(0, |i| i.params.len());
                if let Some(target_scope) = self.scope(module) {
                    for (op, sym) in target_scope.iter() {
                        if sym.local || sym.kind != SymKind::Definition {
                            continue;
                        }
                        let mut copy = sym.clone();
                        copy.arity = copy.arity.saturating_add(inst_params);
                        copy.local = *local;
                        copy.node = Node::Copied {
                            by: m.to_string(),
                            from: sym.node.origin_module().to_string(),
                        };
                        out.entry(format!("{name}!{op}"))
                            .or_insert((op.clone(), copy));
                    }
                }
                if let Some(target_q) = self.qualified_scope(module) {
                    for (qop, (orig_op, sym)) in target_q.iter() {
                        if sym.local || sym.kind != SymKind::Definition {
                            continue;
                        }
                        let mut copy = sym.clone();
                        copy.arity = copy.arity.saturating_add(inst_params);
                        copy.local = *local;
                        copy.node = Node::Copied {
                            by: m.to_string(),
                            from: sym.node.origin_module().to_string(),
                        };
                        out.entry(format!("{name}!{qop}"))
                            .or_insert((orig_op.clone(), copy));
                    }
                }
            }
        }
        Some(out)
    }

    /// The names module `m` sees: its own, then those its EXTENDS and bare INSTANCEs bring in,
    /// less what those modules make LOCAL.
    pub fn scope(&self, m: &str) -> Option<Scope> {
        if let Some(s) = self.scopes.borrow().get(m) {
            return s.clone();
        }
        self.scopes.borrow_mut().insert(m.to_string(), None);
        let s = self.build_scope(m).map(Rc::new);
        self.scopes.borrow_mut().insert(m.to_string(), s.clone());
        s
    }

    /// Whether SANY wraps copied definitions from this scope in substitutions
    pub(crate) fn substitutes(&self, module: &str) -> bool {
        self.scope(module)
            .is_some_and(|sc| sc.values().any(|s| s.kind != SymKind::Definition))
    }

    fn build_scope(&self, m: &str) -> Option<HashMap<String, Sym>> {
        let (md, standard) = self.module(m)?;
        let mut out = HashMap::new();
        let take = |out: &mut HashMap<String, Sym>, from: &str, copy: Option<bool>| {
            let Some(scope) = self.scope(from) else {
                return;
            };
            let substitutes = self.substitutes(from);
            for (n, sym) in scope.iter() {
                let mut sym = sym.clone();
                if sym.local {
                    continue;
                }
                if let Some(local) = copy {
                    // a bare INSTANCE substitutes its constants and variables
                    if sym.kind != SymKind::Definition {
                        continue;
                    }
                    let origin = sym.node.origin_module().to_string();
                    let body_owner = sym.body.owner_module();
                    // SANY wraps the copied body in a SubstInNode only where the instance
                    // substitutes and the body's owning module has constants or variables;
                    // a non-local bare INSTANCE that does not wrap keeps the original
                    // OpDefNode, while a LOCAL or wrapping bare INSTANCE creates a new
                    // declaration
                    let wraps = substitutes && self.substitutes(body_owner);
                    if wraps || local {
                        sym.node = Node::Copied {
                            by: m.to_string(),
                            from: origin,
                        };
                    }
                    if wraps {
                        sym.body = sym.node.clone();
                        sym.body_layers.insert(0, sym.body.clone());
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
                    body_layers: vec![Node::Written(m.to_string())],
                },
            );
        };
        for d in &md.defs {
            let n = d.name.strip_suffix(THEOREM_STATEMENT).unwrap_or(&d.name);
            own(n, SymKind::Definition, d.params.len());
        }
        for c in &md.constants {
            own(
                c,
                SymKind::Constant,
                md.constant_arity.get(c).copied().unwrap_or(0),
            );
        }
        for v in &md.variables {
            own(v, SymKind::Variable, 0);
        }
        Some(out)
    }

    /// How many arguments the declaration `x` names takes in module `m`'s scope, the root
    /// module's when `m` is `None`.
    pub fn arity(&self, m: Option<&str>, x: &str) -> Option<usize> {
        match m {
            None => lookup(&self.root, x).map(|s| s.arity),
            Some(m) => lookup(&*self.scope(m)?, x).map(|s| s.arity),
        }
    }

    /// Whether `m` is a standard module the spec does not shadow, whose operators TLC
    /// implements in Java whatever the module's definitions say.
    pub fn standard_module(&self, m: &str) -> bool {
        self.module(m).is_some_and(|(_, standard)| standard)
    }

    /// The declaration `x` names in module `m`'s scope, which `x <-[m] y` overrides.
    pub fn node(&self, m: &str, x: &str) -> Option<DeclId> {
        let scope = self.scope(m)?;
        decl(&scope, x)
    }

    /// The body the definition `x` names in module `m`'s scope has, which `x <-[m] y` and
    /// `x = [m]v` set: shared with every declaration copying it, and wrapped apart by a
    /// substituting bare INSTANCE.
    pub fn body(&self, m: &str, x: &str) -> Option<DeclId> {
        let scope = self.scope(m)?;
        entry(&scope, x)
            .filter(|(_, s)| s.kind == SymKind::Definition)
            .map(|(n, s)| DeclId {
                name: n.clone(),
                at: s.body.clone(),
            })
    }

    /// Every body layer of definition `x` in module `m`'s scope, outermost substituting bare
    /// `INSTANCE` wrapper first down to the inner written body.
    pub fn body_layers(&self, m: &str, x: &str) -> Vec<DeclId> {
        let Some(scope) = self.scope(m) else {
            return Vec::new();
        };
        entry(&scope, x)
            .filter(|(_, s)| s.kind == SymKind::Definition)
            .map(|(n, s)| {
                s.body_layers
                    .iter()
                    .map(|at| DeclId {
                        name: n.clone(),
                        at: at.clone(),
                    })
                    .collect()
            })
            .unwrap_or_default()
    }

    /// Resolves cfg override entries `(module_scope, name)` through `EXTENDS` and bare
    /// `INSTANCE` inheritance to the `(origin_module, origin_name)` targets they override,
    /// for guarding `LET INSTANCE` definitions whose `origin` names the defining module rather
    /// than an inheriting module named in `[Module]`.
    pub fn let_instance_cfg_overrides<'b>(
        &self,
        entries: impl IntoIterator<Item = (Option<&'b str>, &'b str)>,
    ) -> HashSet<(Option<String>, String)> {
        let mut out = HashSet::new();
        for (module, name) in entries {
            let mut resolved = false;
            let target_mod = module.unwrap_or_else(|| self.root_name());
            for decl in self
                .body_layers(target_mod, name)
                .into_iter()
                .chain(self.body(target_mod, name))
                .chain(self.node(target_mod, name))
            {
                resolved = true;
                out.insert((Some(decl.at.origin_module().to_string()), decl.name.clone()));
                out.insert((Some(decl.at.owner_module().to_string()), decl.name));
            }
            if let Some(m) = module {
                out.insert((Some(m.to_string()), name.to_string()));
            } else if !resolved {
                out.insert((None, name.to_string()));
            }
        }
        out
    }

    /// The definition `x` names in the root module's scope, which a cfg value for `x` replaces.
    pub fn root_node(&self, x: &str) -> Option<DeclId> {
        decl(&self.root, x)
    }
}

/// The names `md` declares or defines `LOCAL`.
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

/// The cfg's name `x` in `scope`, an operator symbol by the spelling the lowered modules give it.
fn lookup<'s>(scope: &'s HashMap<String, Sym>, x: &str) -> Option<&'s Sym> {
    entry(scope, x).map(|(_, s)| s)
}

/// The name `x` is held by in `scope`, and what it names there.
fn entry<'s>(scope: &'s HashMap<String, Sym>, x: &str) -> Option<(&'s String, &'s Sym)> {
    scope.get_key_value(x).or_else(|| {
        canonical_name(x)
            .and_then(spelling)
            .and_then(|l| scope.get_key_value(l))
    })
}

/// The declaration of the definition `x` names in `scope`.
fn decl(scope: &HashMap<String, Sym>, x: &str) -> Option<DeclId> {
    entry(scope, x)
        .filter(|(_, s)| s.kind == SymKind::Definition)
        .map(|(n, s)| DeclId {
            name: n.clone(),
            at: s.node.clone(),
        })
}

#[cfg(test)]
mod tests;
