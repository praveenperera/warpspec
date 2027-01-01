//! The definitions and modules SANY parameterizes by an instance's substitutions, and the names
//! a module declares LOCAL

use std::collections::{HashMap, HashSet};
use warpspec_syntax::lower::{Decl, Module};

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

/// The modules whose definitions TLC computes anew at each use rather than once at startup:
/// those an `INSTANCE` instantiates that declare or transitively `EXTENDS` a `CONSTANT` or
/// `VARIABLE` (`ModuleNode.processConstantDefns`), as a module extending them reads their
/// definitions; the copies an `INSTANCE` makes of them TLC keeps.
pub fn unkept_modules(sources: &HashMap<String, Result<Module, String>>) -> HashSet<String> {
    let instantiated: HashSet<&str> = sources
        .values()
        .filter_map(|m| m.as_ref().ok())
        .flat_map(|m| m.instantiated_modules())
        .collect();
    instantiated
        .into_iter()
        .filter(|n| parameterized(sources, n))
        .map(str::to_string)
        .collect()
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
