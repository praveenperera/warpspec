//! Expanding `LET`-scoped `INSTANCE` definitions into local `LET` bindings

use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use warpspec_syntax::lower::{self, Ast, Def, Module};

use super::modules::{LoadScope, load_module};

/// Expands every `LET`-scoped [`Ast::LetInstance`] in `m` into a local [`Ast::Let`] in place,
/// after `m`'s own operator symbols have been resolved and without touching module-level definitions
pub(super) fn expand_let_instances(scope: &mut LoadScope<'_>, m: &mut Module) {
    fn has_let_instance(a: &Ast) -> bool {
        matches!(a, Ast::LetInstance(..)) || lower::children(a).into_iter().any(has_let_instance)
    }
    type LoadedGroup = (Vec<Module>, Vec<HashMap<String, Vec<u32>>>);
    fn load_group<'g>(
        scope: &mut LoadScope<'_>,
        groups: &'g mut HashMap<String, Option<LoadedGroup>>,
        module: &str,
    ) -> Option<&'g LoadedGroup> {
        if !groups.contains_key(module) {
            let mut group = Vec::new();
            let mut group_stacks = Vec::new();
            let loaded = load_module(scope, module, &mut group, &mut group_stacks)
                .ok()
                .map(|()| (group, group_stacks));
            groups.insert(module.to_string(), loaded);
        }
        groups.get(module).and_then(Option::as_ref)
    }
    fn collect_inst_info(
        scope: &mut LoadScope<'_>,
        groups: &mut HashMap<String, Option<LoadedGroup>>,
        a: &Ast,
        ext_names: &mut HashSet<String>,
        decl_params: &mut HashMap<String, HashSet<String>>,
    ) {
        if let Ast::LetInstance(inst, _) = a
            && !decl_params.contains_key(&inst.module)
            && let Some((group, _)) = load_group(scope, groups, &inst.module)
        {
            ext_names.extend(lower::free_external_names(group));
            decl_params.insert(inst.module.clone(), lower::declared_params(group));
        }
        for c in lower::children(a) {
            collect_inst_info(scope, groups, c, ext_names, decl_params);
        }
    }
    fn collect_exported_standard_defs(
        scope: &LoadScope<'_>,
        root_mod: &str,
        prefix: &str,
        defs: &mut Vec<Arc<Def>>,
    ) {
        let mut visited = HashSet::new();
        let mut stack = vec![root_mod.to_string()];
        while let Some(name) = stack.pop() {
            if !visited.insert(name.clone()) {
                continue;
            }
            let m = if let Some((sm, _)) = scope.standard.get(&name) {
                let locals: HashSet<&str> = sm
                    .decls
                    .iter()
                    .filter_map(|d| match d {
                        lower::Decl::Sym {
                            name, local: true, ..
                        } => Some(name.as_str()),
                        _ => None,
                    })
                    .collect();
                for d in &sm.defs {
                    if locals.contains(d.name.as_str()) {
                        continue;
                    }
                    defs.push(Arc::new(Def {
                        name: format!("{prefix}!__std_{name}!{}", d.name),
                        params: d.params.clone(),
                        op_arity: d.op_arity.clone(),
                        body: d.body.clone(),
                        in_recursive: d.in_recursive,
                        origin: Some((name.clone(), d.name.clone())),
                        instance: lower::InstanceRole::LetLevelOnly,
                    }));
                }
                sm
            } else if let Some(Ok(um)) = scope.sources.get(&name) {
                um
            } else {
                continue;
            };
            for ext in &m.extends {
                stack.push(ext.clone());
            }
            for inst in &m.instances {
                if !inst.local {
                    stack.push(inst.module.clone());
                }
            }
        }
    }
    fn walk(
        scope: &mut LoadScope<'_>,
        groups: &mut HashMap<String, Option<LoadedGroup>>,
        a: &Ast,
    ) -> Ast {
        match a {
            Ast::LetInstance(inst, body) => {
                let subs = inst
                    .subs
                    .iter()
                    .map(|(x, e)| (x.clone(), walk(scope, groups, e)))
                    .collect();
                let mut inst = lower::Instance {
                    subs,
                    ..(**inst).clone()
                };
                let body = walk(scope, groups, body);
                let key = if inst.name.is_empty() {
                    inst.module.clone()
                } else {
                    inst.name.clone()
                };
                let Some((group, group_stacks)) = load_group(scope, groups, &inst.module) else {
                    scope.scoping.skipped.insert(key);
                    return Ast::Let(Vec::new(), Box::new(body));
                };
                let group = group.as_slice();
                let group_stacks = group_stacks.as_slice();
                scope.bindings.implicit(&mut inst, group);
                match scope.let_overrides.expand(&mut inst, group, &body) {
                    Ok(x) => {
                        let prefix = if inst.name.is_empty() {
                            String::new()
                        } else {
                            format!("{}!", inst.name)
                        };
                        let is_exported = |d: &Def| {
                            d.instance != lower::InstanceRole::Substitution
                                && d.name.strip_prefix(&prefix).is_some_and(|inner| {
                                    scope
                                        .bindings
                                        .plan
                                        .symbol(&inst.module, inner)
                                        .is_some_and(|s| s.is_exported())
                                })
                        };
                        let kept: HashSet<String> = x.defs.iter().map(|d| d.name.clone()).collect();
                        let mut defs: Vec<Arc<Def>> = x
                            .defs
                            .into_iter()
                            .map(|d| {
                                if is_exported(&d) {
                                    d
                                } else {
                                    let instance = match d.instance {
                                        lower::InstanceRole::Plain => {
                                            lower::InstanceRole::LetPrivate
                                        }
                                        lower::InstanceRole::SubstitutedCopy => {
                                            lower::InstanceRole::LetPrivateSubstituted
                                        }
                                        other => other,
                                    };
                                    Arc::new(Def {
                                        name: d.name.clone(),
                                        params: d.params.clone(),
                                        op_arity: d.op_arity.clone(),
                                        body: d.body.clone(),
                                        in_recursive: d.in_recursive,
                                        origin: d.origin.clone(),
                                        instance,
                                    })
                                }
                            })
                            .collect();
                        // `LetOverrides::expand` prunes definitions unreachable from `body` when
                        // the instantiated module declares variables; retain pruned definitions as
                        // level-only so TLC's `getLevelBound` still walks every exported def in
                        // SANY's `LetInNode.getLets()`
                        let pruned_any = group.iter().any(|gm| {
                            gm.defs
                                .iter()
                                .any(|d| !kept.contains(&format!("{prefix}{}", d.name)))
                        });
                        if pruned_any && let Ok(full) = lower::expand(&inst, group) {
                            let full = if inst.params.is_empty() {
                                Ok(full)
                            } else {
                                lower::pinst::parameterize(&inst, group, full)
                            };
                            if let Ok(full) = full {
                                for d in full.defs {
                                    if kept.contains(&d.name) {
                                        continue;
                                    }
                                    let instance = if is_exported(&d) {
                                        lower::InstanceRole::LetLevelOnly
                                    } else {
                                        lower::InstanceRole::LetPrivateLevelOnly
                                    };
                                    defs.push(Arc::new(Def {
                                        name: d.name.clone(),
                                        params: d.params.clone(),
                                        op_arity: d.op_arity.clone(),
                                        body: d.body.clone(),
                                        in_recursive: d.in_recursive,
                                        origin: d.origin.clone(),
                                        instance,
                                    }));
                                }
                            }
                        }
                        // Standard modules are skipped by `load_module`, but SANY still places
                        // their exported definitions (e.g. `Naturals` `a - b == CHOOSE n : ...`)
                        // into `LetInNode.getLets()`, so TLC's `getLevelBound` walks their TLA+
                        // bodies
                        collect_exported_standard_defs(scope, &inst.module, &prefix, &mut defs);
                        let mut inner_stacks: HashMap<String, Vec<u32>> = HashMap::new();
                        for d in &defs {
                            if d.instance == lower::InstanceRole::Substitution {
                                continue;
                            }
                            if let Some(inner) = d.name.strip_prefix(&prefix)
                                && let Some(stack) = group
                                    .iter()
                                    .zip(group_stacks)
                                    .rev()
                                    .find(|(g, _)| g.defs.iter().any(|gd| gd.name == inner))
                                    .and_then(|(_, st)| st.get(inner))
                                && !stack.is_empty()
                            {
                                inner_stacks.insert(d.name.clone(), stack.clone());
                            }
                        }
                        if !inner_stacks.is_empty() {
                            let group_key: Vec<String> =
                                defs.iter().map(|d| d.name.clone()).collect();
                            scope.let_subst_groups.insert(group_key, inner_stacks);
                        }
                        Ast::Let(defs, Box::new(body))
                    }
                    _ => {
                        scope.scoping.skipped.insert(key);
                        Ast::Let(Vec::new(), Box::new(body))
                    }
                }
            }
            _ => lower::map_children(a, &mut |c| walk(scope, groups, c)),
        }
    }
    if !m.defs.iter().any(|d| has_let_instance(&d.body))
        && !m.assumes.iter().any(|a| has_let_instance(&a.expr))
    {
        return;
    }
    let mut groups: HashMap<String, Option<LoadedGroup>> = HashMap::new();
    let mut ext_names = HashSet::new();
    let mut decl_params = HashMap::new();
    for d in &m.defs {
        if has_let_instance(&d.body) {
            collect_inst_info(
                scope,
                &mut groups,
                &d.body,
                &mut ext_names,
                &mut decl_params,
            );
        }
    }
    for a in &m.assumes {
        if has_let_instance(&a.expr) {
            collect_inst_info(
                scope,
                &mut groups,
                &a.expr,
                &mut ext_names,
                &mut decl_params,
            );
        }
    }
    m.defs = m
        .defs
        .iter()
        .map(|d| {
            if !has_let_instance(&d.body) {
                return d.clone();
            }
            let cleaned = lower::alpha_rename_let_instance_shadows(d, &ext_names, &decl_params);
            Arc::new(Def {
                name: cleaned.name,
                params: cleaned.params,
                op_arity: cleaned.op_arity,
                in_recursive: cleaned.in_recursive,
                body: walk(scope, &mut groups, &cleaned.body),
                instance: cleaned.instance,
                origin: cleaned.origin,
            })
        })
        .collect();
    for a in &mut m.assumes {
        if has_let_instance(&a.expr) {
            let cleaned =
                lower::alpha_rename_let_instance_shadows_ast(&a.expr, &ext_names, &decl_params);
            a.expr = walk(scope, &mut groups, &cleaned);
        }
    }
}
