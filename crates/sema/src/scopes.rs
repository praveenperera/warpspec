//! SANY `(ModuleId, DeclId)` lexical scope resolution across `EXTENDS`, `LOCAL`, and bare
//! `INSTANCE` copies.
//!
//! Shared by both `warpspec-gen` (`gen/src/subst.rs`) and `warpspec-interp` (`interp/src/load.rs`)
//! so every evaluator agrees on which declaration a name resolves to in each module's scope,
//! which bare `INSTANCE` copies wrap their body in a `SubstInNode`, and how `.cfg` overrides
//! check against and bind to declarations.

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use warpspec_syntax::lower::{Decl, Module, THEOREM_STATEMENT, canonical_name, spelling};

use crate::cfg::CfgBase;

/// Compact identifier for a module registered in a [`Scopes`] table.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ModuleId(pub u32);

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
    /// Deterministic `ModuleId` table for every loaded user and standard module.
    module_names: Vec<String>,
    module_ids: HashMap<String, ModuleId>,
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
        let mut names: Vec<String> = user
            .iter()
            .filter(|(_, v)| v.is_ok())
            .map(|(k, _)| k.clone())
            .chain(standard.keys().cloned())
            .collect();
        names.sort();
        names.dedup();
        let module_ids: HashMap<String, ModuleId> = names
            .iter()
            .enumerate()
            .map(|(i, n)| (n.clone(), ModuleId(i as u32)))
            .collect();

        let mut s = Self {
            user,
            standard,
            root_name: root.to_string(),
            root: Rc::default(),
            module_names: names,
            module_ids,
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

    /// The [`ModuleId`] for module `name`, if loaded.
    pub fn module_id(&self, name: &str) -> Option<ModuleId> {
        self.module_ids.get(name).copied()
    }

    /// The module name for [`ModuleId`].
    pub fn module_name(&self, id: ModuleId) -> &str {
        &self.module_names[id.0 as usize]
    }

    /// Every loaded module's `(ModuleId, &str)`.
    pub fn modules(&self) -> impl Iterator<Item = (ModuleId, &str)> {
        self.module_names
            .iter()
            .enumerate()
            .map(|(i, n)| (ModuleId(i as u32), n.as_str()))
    }

    /// Resolves `name` in module `module`'s lexical scope.
    pub fn resolve_in(&self, module: ModuleId, name: &str) -> Option<Sym> {
        let scope = self.scope(self.module_name(module))?;
        lookup(&scope, name).cloned()
    }

    /// Resolves `name` to its [`DeclId`] in module `module`'s lexical scope.
    pub fn decl_in(&self, module: ModuleId, name: &str) -> Option<DeclId> {
        let scope = self.scope(self.module_name(module))?;
        decl(&scope, name)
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

    /// Whether the root module's scope holds a definition `n`, which a cfg value replaces as
    /// TLC does: a LOCAL definition of a module the root extends is out of its reach.
    pub fn root_defines(&self, n: &str) -> bool {
        lookup(&self.root, n).is_some_and(|s| s.kind == SymKind::Definition)
    }

    /// Definitions in the root module's scope written in an unlowered non-Java module (such as
    /// `TLAPS` or `Reals`), mapped to the owning module name.
    pub fn skipped_root_defs(&self) -> HashMap<String, String> {
        self.root
            .iter()
            .filter(|(_, sym)| sym.kind == SymKind::Definition && !sym.standard)
            .filter_map(|(name, sym)| {
                let origin = sym.node.origin_module();
                self.standard
                    .get(origin)
                    .is_some_and(|(_, java)| !java)
                    .then(|| (name.clone(), origin.to_string()))
            })
            .collect()
    }

    /// The first operator the cfg names that only a LOCAL definition of a module the root
    /// extends defines, which TLC cannot find ("specified in the configuration file is not
    /// defined in the specification"), with what the cfg names it as.
    pub fn hidden(&self, cfg: &CfgBase) -> Option<(&'static str, String)> {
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

    /// Whether module `a` reads module `b`, through EXTENDS and INSTANCE at any depth: SANY
    /// finishes `b` first, so TLC applies a cfg override scoped to `a` after one scoped to `b`.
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
                .map(String::as_str)
                .chain(md.instantiated_modules())
            {
                if n == b {
                    return true;
                }
                if seen.insert(n.to_string()) {
                    stack.push(n.to_string());
                }
            }
        }
        false
    }

    /// The definition `x` names in the root module's scope, which a cfg value for `x` replaces.
    pub fn root_node(&self, x: &str) -> Option<DeclId> {
        decl(&self.root, x)
    }

    /// The spec's modules whose scope reads the body `body` for `body.name`, excluding those
    /// whose declaration matches `shadowed` (such as the root declaration when an unscoped cfg
    /// override sits on it, which TLC's lookup reads before the body).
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

/// SANY's level of each zero-argument definition in scope of each loaded module, by
/// `(module_name, def_name)` (0 constant, 1 state, 2 action, 3 temporal), used to identify
/// constant definitions TLC computes at startup (`SpecProcessor.processConstantDefns`).
pub fn sany_levels(checked: &warpspec_syntax::Checked) -> HashMap<(String, String), u8> {
    use warpspec_syntax::resolved::Level;
    let Some(spec) = checked.spec() else {
        return HashMap::new();
    };
    let mut out = HashMap::new();
    for m in spec.modules() {
        for d in m.definitions().filter(|d| d.arity() == 0) {
            let Some(level) = d.level() else { continue };
            let l = match level {
                Level::Constant => 0,
                Level::State => 1,
                Level::Action => 2,
                Level::Temporal => 3,
            };
            out.insert((m.name().to_string(), d.name().to_string()), l);
        }
    }
    out
}

/// The modules whose definitions TLC computes anew at each use rather than once at startup:
/// those an `INSTANCE` instantiates that declare a `CONSTANT` or `VARIABLE`
/// (`ModuleNode.processConstantDefns`), as a module extending them reads their definitions;
/// the copies an `INSTANCE` makes of them TLC keeps
pub struct Unkept<'s> {
    sources: &'s HashMap<String, Result<Module, String>>,
    modules: HashSet<&'s str>,
}

impl<'s> Unkept<'s> {
    /// Those among the loaded `sources`
    pub fn new(sources: &'s HashMap<String, Result<Module, String>>) -> Self {
        let modules = sources
            .values()
            .filter_map(|m| m.as_ref().ok())
            .flat_map(|m| m.instantiated_modules())
            .filter(|n| parameterized(sources, n))
            .collect();
        Unkept { sources, modules }
    }

    /// Whether TLC computes the definitions of `module` anew at each use
    pub fn contains(&self, module: &str) -> bool {
        self.modules.contains(module)
    }

    /// Whether what `module` writes reads the definition it knows as `name` as written, not by
    /// a value TLC computed at startup. A copy of `module` still reads `module`'s own
    /// definition, so this holds inside a copy whose namesakes TLC keeps
    pub fn reads_as_written(&self, module: &str, name: &str) -> bool {
        self.owner(module, name, &mut HashSet::new())
            .is_some_and(|m| self.contains(m))
    }

    /// The module that holds the definition `module` knows as `name`: it, where it writes the
    /// definition or makes it with an `INSTANCE`, or a module it extends. A bare `INSTANCE` of a
    /// module that declares no parameter shares that module's definitions as `EXTENDS` does
    fn owner(&self, module: &str, name: &str, seen: &mut HashSet<&'s str>) -> Option<&'s str> {
        let (key, m) = self.sources.get_key_value(module)?;
        let m = m.as_ref().ok()?;
        if !seen.insert(key) {
            return None;
        }
        for d in &m.decls {
            match d {
                Decl::Sym { name: n, .. } if n == name => return Some(key),
                Decl::Instance { name: i, .. }
                    if !i.is_empty()
                        && name
                            .strip_prefix(i.as_str())
                            .is_some_and(|rest| rest.starts_with('!')) =>
                {
                    return Some(key);
                }
                Decl::Instance {
                    name: i, module, ..
                } if i.is_empty() => {
                    if let Some(owner) = self.owner(module, name, seen) {
                        return Some(match parameterized(self.sources, module) {
                            true => key,
                            false => owner,
                        });
                    }
                }
                Decl::Sym { .. } | Decl::Instance { .. } => {}
            }
        }
        m.extends.iter().find_map(|e| self.owner(e, name, seen))
    }
}

/// Whether `module` or any module it transitively `EXTENDS` declares a `CONSTANT` or `VARIABLE`
/// (matching SANY's `!ModuleNode.isParameterFree()`)
fn parameterized(sources: &HashMap<String, Result<Module, String>>, module: &str) -> bool {
    fn has_params<'a>(
        sources: &'a HashMap<String, Result<Module, String>>,
        module: &str,
        seen: &mut HashSet<&'a str>,
    ) -> bool {
        let Some((key, Ok(m))) = sources.get_key_value(module) else {
            return false;
        };
        if !seen.insert(key.as_str()) {
            return false;
        }
        !m.constants.is_empty()
            || !m.variables.is_empty()
            || m.extends.iter().any(|e| has_params(sources, e, seen))
    }
    has_params(sources, module, &mut HashSet::new())
}

/// The definitions the root module `root` sees: its own (LOCAL ones too), and what each
/// module it extends or instantiates without a name exports (leaving out LOCAL ones).
pub fn visible_names(
    sources: &HashMap<String, Result<Module, String>>,
    root: &str,
) -> HashSet<String> {
    fn exported(
        sources: &HashMap<String, Result<Module, String>>,
        name: &str,
        seen: &mut HashSet<String>,
        out: &mut HashSet<String>,
    ) {
        if !seen.insert(name.to_string()) {
            return;
        }
        let Some(Ok(m)) = sources.get(name) else {
            return;
        };
        for d in &m.decls {
            match d {
                Decl::Sym {
                    name, local: false, ..
                } => {
                    out.insert(name.clone());
                }
                Decl::Instance {
                    name,
                    module,
                    local: false,
                } if name.is_empty() => exported(sources, module, seen, out),
                _ => {}
            }
        }
        for e in &m.extends {
            exported(sources, e, seen, out);
        }
    }
    let mut out = HashSet::new();
    let Some(Ok(m)) = sources.get(root) else {
        return out;
    };
    let mut seen = HashSet::from([root.to_string()]);
    for d in &m.decls {
        match d {
            Decl::Sym { name, .. } => {
                out.insert(name.clone());
            }
            Decl::Instance { name, module, .. } if name.is_empty() => {
                exported(sources, module, &mut seen, &mut out);
            }
            _ => {}
        }
    }
    for e in &m.extends {
        exported(sources, e, &mut seen, &mut out);
    }
    out
}

/// The names a module other than `root` defines `LOCAL`ly (itself or via a `LOCAL INSTANCE`),
/// which its importers never see.
pub fn local_names(
    sources: &HashMap<String, Result<Module, String>>,
    root: &str,
) -> HashSet<String> {
    fn defined(
        sources: &HashMap<String, Result<Module, String>>,
        name: &str,
        seen: &mut HashSet<String>,
        out: &mut HashSet<String>,
    ) {
        if !seen.insert(name.to_string()) {
            return;
        }
        if let Some(Ok(m)) = sources.get(name) {
            out.extend(m.defs.iter().map(|d| d.name.clone()));
            for e in &m.extends {
                defined(sources, e, seen, out);
            }
        }
    }
    let mut names = HashSet::new();
    for (name, m) in sources {
        let Ok(m) = m else { continue };
        if name == root {
            continue;
        }
        for d in &m.decls {
            match d {
                Decl::Sym {
                    name, local: true, ..
                } => {
                    names.insert(name.clone());
                }
                Decl::Instance {
                    name,
                    module,
                    local: true,
                } if name.is_empty() => {
                    defined(sources, module, &mut HashSet::new(), &mut names);
                }
                _ => {}
            }
        }
    }
    names
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicUsize, Ordering};
    use warpspec_syntax::{Library, check_file, lower};

    static SEQ: AtomicUsize = AtomicUsize::new(0);

    fn load_modules(
        root_name: &str,
        root_src: &str,
        extra: &[(&'static str, &'static str)],
    ) -> HashMap<String, Result<Module, String>> {
        let dir = std::env::temp_dir().join(format!(
            "warpspec-sema-scopes-{}-{}",
            std::process::id(),
            SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        let _ = std::fs::create_dir_all(&dir);
        let root_path = dir.join(format!("{root_name}.tla"));
        std::fs::write(&root_path, root_src).unwrap();
        let mut lib = Library::default();
        for &(name, src) in extra {
            lib = lib.with_module(name, src);
        }
        let checked = check_file(&root_path, &lib);
        let _ = std::fs::remove_dir_all(&dir);
        assert!(checked.accepted(), "{:?}", checked.errors());
        let mut out = HashMap::new();
        for f in checked.sources() {
            if !crate::shadow::is_standard_module(&f.name) {
                let m = lower::lower(&f.module).map_err(|e| e.to_string());
                out.insert(f.name.to_string(), m);
            }
        }
        out
    }

    #[test]
    fn resolves_local_and_bare_instance_declarations_by_module_and_decl_id() {
        let base = "---- MODULE Base ----\nCONSTANT C\nF == C\nLOCAL H == 1\n====\n";
        let root = "---- MODULE Root ----\nCONSTANT X\nINSTANCE Base WITH C <- X\nG == F\n====\n";
        let user = load_modules("Root", root, &[("Base", base)]);
        let std = HashMap::new();
        let scopes = Scopes::new(&user, &std, "Root");

        let root_id = scopes.module_id("Root").unwrap();
        let base_id = scopes.module_id("Base").unwrap();

        // Bare INSTANCE of Base with CONSTANT C wraps F into a new Copied declaration in Root.
        let root_f = scopes.decl_in(root_id, "F").unwrap();
        let base_f = scopes.decl_in(base_id, "F").unwrap();
        assert_eq!(
            root_f.at,
            Node::Copied {
                by: "Root".into(),
                from: "Base".into()
            }
        );
        assert_eq!(base_f.at, Node::Written("Base".into()));

        // LOCAL H is visible in Base but hidden from Root.
        assert!(scopes.resolve_in(base_id, "H").is_some());
        assert!(scopes.resolve_in(root_id, "H").is_none());
        assert!(scopes.reads("Root", "Base"));
        assert!(!scopes.reads("Base", "Root"));
    }

    #[test]
    fn non_substituting_bare_instance_shares_written_decl_id() {
        let base = "---- MODULE Base ----\nF == 1\n====\n";
        let root = "---- MODULE Root ----\nINSTANCE Base\nG == F\n====\n";
        let user = load_modules("Root", root, &[("Base", base)]);
        let std = HashMap::new();
        let scopes = Scopes::new(&user, &std, "Root");

        assert_eq!(scopes.node("Root", "F"), scopes.node("Base", "F"));
        assert_eq!(scopes.body("Root", "F"), scopes.body("Base", "F"));
    }

    #[test]
    fn let_instance_cfg_overrides_resolves_inherited_scopes() {
        let origin = "---- MODULE Origin ----\nFoo == 1\n====\n";
        let helper = "---- MODULE Helper ----\nEXTENDS Origin\nCheck == Foo\n====\n";
        let other = "---- MODULE Other ----\nBar == 2\n====\n";
        let root =
            "---- MODULE Root ----\nBar == 9\nInv == LET H == INSTANCE Helper IN H!Foo\n====\n";
        let user = load_modules(
            "Root",
            root,
            &[("Origin", origin), ("Helper", helper), ("Other", other)],
        );
        let std = HashMap::new();
        let scopes = Scopes::new(&user, &std, "Root");

        let resolved = scopes.let_instance_cfg_overrides([(Some("Helper"), "Foo"), (None, "Bar")]);
        assert!(resolved.contains(&(Some("Origin".into()), "Foo".into())));
        assert!(resolved.contains(&(Some("Helper".into()), "Foo".into())));
        assert!(resolved.contains(&(Some("Root".into()), "Bar".into())));
        assert!(!resolved.contains(&(Some("Other".into()), "Bar".into())));
        assert!(!resolved.contains(&(None, "Bar".into())));
    }

    #[test]
    fn unkept_marks_instantiated_module_with_inherited_parameters() {
        let e = "---- MODULE E ----\nVARIABLE y\nZE == TRUE \\/ TRUE\n====\n";
        let n = "---- MODULE N ----\nEXTENDS E\nZN == TRUE \\/ TRUE\nAN == ZN /\\ y' = y\n====\n";
        let ext = "---- MODULE Ext ----\nVARIABLE x\nI == INSTANCE N WITH y <- x\n====\n";
        let user = load_modules("Ext", ext, &[("E", e), ("N", n)]);
        let unkept = Unkept::new(&user);
        assert!(unkept.contains("N"));
        assert!(!unkept.contains("E"));
        assert!(unkept.reads_as_written("N", "ZN"));
        assert!(!unkept.reads_as_written("N", "ZE"));

        let e3 = "---- MODULE E3 ----\nZE == TRUE \\/ TRUE\n====\n";
        let n3 = "---- MODULE N3 ----\nEXTENDS E3\nZN == TRUE \\/ TRUE\n====\n";
        let ext3 = "---- MODULE Ext3 ----\nVARIABLE x\nI == INSTANCE N3\n====\n";
        let user3 = load_modules("Ext3", ext3, &[("E3", e3), ("N3", n3)]);
        let unkept3 = Unkept::new(&user3);
        assert!(!unkept3.contains("N3"));
        assert!(!unkept3.reads_as_written("N3", "ZN"));
    }
}
