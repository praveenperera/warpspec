//! The definitions and modules SANY parameterizes by an instance's substitutions, and the names
//! a module declares LOCAL

use std::collections::{HashMap, HashSet};
use warpspec_syntax::lower::{Decl, Module};
use warpspec_syntax::resolved::{DeclKey, ModuleRef};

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

/// Whether `module` or any module it transitively `EXTENDS` declares a `CONSTANT` or `VARIABLE`
/// (matching SANY's `!ModuleNode.isParameterFree()`), resolving module names through `lookup`
pub fn parameterized_with<'a>(
    mut lookup: impl FnMut(&str) -> Option<&'a Module>,
    module: &str,
) -> bool {
    fn has_params<'a>(
        lookup: &mut impl FnMut(&str) -> Option<&'a Module>,
        module: &str,
        seen: &mut HashSet<String>,
    ) -> bool {
        if !seen.insert(module.to_string()) {
            return false;
        }
        let Some(m) = lookup(module) else {
            return false;
        };
        !m.constants.is_empty()
            || !m.variables.is_empty()
            || m.extends.iter().any(|e| has_params(lookup, e, seen))
    }
    has_params(&mut lookup, module, &mut HashSet::new())
}

/// Whether `module` or any module it transitively `EXTENDS` declares a `CONSTANT` or `VARIABLE`
/// (matching SANY's `!ModuleNode.isParameterFree()`)
pub fn parameterized(sources: &HashMap<String, Result<Module, String>>, module: &str) -> bool {
    parameterized_with(
        |name| sources.get(name).and_then(|res| res.as_ref().ok()),
        module,
    )
}

/// Where TLC's startup computes a definition: in the turn of one of the modules it loads, in
/// that module's order
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct StartupTurn {
    /// The module, by its place in TLC's table of modules
    pub module: usize,
    at: usize,
}

/// The declarations TLC's startup reaches, as `SpecProcessor.processConstantDefns` does: each
/// definition SANY's context of a module holds, where that module and the one the definition
/// belongs to are both [processed](Self::processes), then those of the modules nested in it
///
/// An INSTANCE of a module without parameters shares that module's definitions, and of any other
/// makes definitions of its own. The text it copies still reads the instantiated module's, which
/// startup never reaches where that module declares a parameter
#[derive(Clone, Debug, Default)]
pub struct StartupOrder {
    turns: HashMap<DeclKey, StartupTurn>,
}

impl StartupOrder {
    /// The order over `modules`, TLC's table of modules
    pub fn of<'a>(modules: impl IntoIterator<Item = ModuleRef<'a>>) -> Self {
        let mut order = Self::default();
        for (module, m) in modules.into_iter().enumerate() {
            if Self::processes(m) {
                order.visit(m, module);
            }
        }
        order
    }

    /// `ModuleNode.processConstantDefns`: an instantiated module is processed only where neither
    /// it nor a module it extends declares a constant or a variable
    fn processes(m: ModuleRef<'_>) -> bool {
        !m.is_instantiated() || (m.constants().is_empty() && m.variables().is_empty())
    }

    fn visit(&mut self, m: ModuleRef<'_>, module: usize) {
        for d in m.definitions() {
            if d.defined_in().is_none_or(Self::processes) {
                let at = self.turns.len();
                (self.turns.entry(d.key())).or_insert(StartupTurn { module, at });
            }
        }
        // TLC asks nothing of a nested module itself
        for inner in m.inner_modules() {
            self.visit(inner, module);
        }
    }

    /// The modules of `table`, and those nested in them, that startup reaches a definition of
    pub fn modules<'a>(
        &self,
        table: impl IntoIterator<Item = ModuleRef<'a>>,
    ) -> Vec<ModuleRef<'a>> {
        let mut modules: Vec<ModuleRef<'a>> = table.into_iter().collect();
        let mut at = 0;
        while let Some(m) = modules.get(at) {
            let inner: Vec<_> = m.inner_modules().collect();
            modules.splice(at + 1..at + 1, inner);
            at += 1;
        }
        modules.retain(|m| m.definitions().any(|d| self.turn(d.key()).is_some()));
        modules
    }

    /// Where startup reaches the declaration `key`, none where it leaves each use to compute it
    pub fn turn(&self, key: DeclKey) -> Option<StartupTurn> {
        self.turns.get(&key).copied()
    }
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
