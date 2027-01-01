//! The module names each module can see, as SANY's `ModuleRelatives` binds them, and the next
//! name no context resolves

use super::{ModId, ModPtr, Spec};
use crate::ast;
use crate::ast::{DefKind, Unit};
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

/// What the next pass of `loadSpec`'s loop resolves
#[derive(Clone, Copy)]
pub(super) enum Next {
    Extension,
    Instantiation,
}

pub(super) fn bind_if_not_bound(
    context: &mut HashMap<Rc<str>, ModId>,
    name: &Rc<str>,
    module: ModId,
) {
    context.entry(name.clone()).or_insert(module);
}

/// For each name a top-level INSTANCE of `module`'s body names, whether an inner module of
/// that name comes before the first such INSTANCE
pub(super) fn internal_instances(module: &ast::Module) -> Vec<(Rc<str>, bool)> {
    let mut inner_seen: Vec<Rc<str>> = Vec::new();
    let mut first: Vec<(Rc<str>, bool)> = Vec::new();
    for unit in &module.units {
        let instance = match unit {
            Unit::Module(inner) => {
                inner_seen.push(inner.name.name.clone());
                continue;
            }
            Unit::Instance { instance, .. } => instance,
            Unit::Def(ast::Def {
                kind: DefKind::Instance { instance, .. },
                ..
            }) => instance,
            _ => continue,
        };
        let name = &instance.module.name;
        if !first.iter().any(|(seen, _)| seen == name) {
            first.push((name.clone(), inner_seen.contains(name)));
        }
    }
    first
}

impl Spec<'_> {
    /// `determineModuleRelationships`: a module's context is fixed when it is created, before
    /// its inner modules, so it sees only the peers defined before it
    pub(super) fn add_module(
        &mut self,
        unit: usize,
        module: &ast::Module,
        parent: Option<ModId>,
    ) -> ModId {
        let id = self.mods.len();
        self.mods.push(ModPtr {
            name: module.name.name.clone(),
            unit,
            parent,
            inner: Vec::new(),
            extends: module.extends.iter().map(|e| e.name.clone()).collect(),
            instances: module.instantiated.iter().map(|i| i.name.clone()).collect(),
            internal_instances: internal_instances(module),
            context: HashMap::new(),
        });
        if let Some(parent) = parent {
            self.mods[parent].inner.push(id);
        }
        self.calculate_context(id);
        for unit_item in &module.units {
            if let Unit::Module(inner) = unit_item {
                self.add_module(unit, inner, Some(id));
            }
        }
        id
    }

    /// `calculateContextWithinParseUnit`
    fn calculate_context(&mut self, current: ModId) {
        let mut context = HashMap::new();
        let mut ancestor = current;
        while let Some(parent) = self.mods[ancestor].parent {
            for (name, &module) in &self.mods[parent].context {
                bind_if_not_bound(&mut context, name, module);
            }
            // the parent's inner modules so far end with `ancestor` itself
            let peers = &self.mods[parent].inner;
            for &peer in &peers[..peers.len() - 1] {
                bind_if_not_bound(&mut context, &self.mods[peer].name, peer);
            }
            ancestor = parent;
        }
        self.mods[current].context = context;
        self.handle_extensions(current, current, &mut HashSet::new());
    }

    /// `handleExtensions`: the inner modules of a module `other` extends become visible to
    /// `current`, and so do those of the modules it extends in turn
    fn handle_extensions(&mut self, current: ModId, other: ModId, visited: &mut HashSet<ModId>) {
        if !visited.insert(other) {
            return;
        }
        for extendee in self.mods[other].extends.clone() {
            let Some(&resolved) = self.mods[current].context.get(&extendee) else {
                continue;
            };
            for inner in self.mods[resolved].inner.clone() {
                let name = self.mods[inner].name.clone();
                bind_if_not_bound(&mut self.mods[current].context, &name, inner);
                self.handle_extensions(current, resolved, visited);
            }
        }
    }

    /// Find the first unresolved name in SANY order. Only an INSTANCE can
    /// resolve to an earlier inner module outside the current context.
    pub(super) fn unresolved(
        &self,
        current: ModId,
        next: Next,
        visited: &mut HashSet<ModId>,
    ) -> Option<(Rc<str>, ModId, Next)> {
        if !visited.insert(current) {
            return None;
        }
        let module = &self.mods[current];
        let names = match next {
            Next::Extension => &module.extends,
            Next::Instantiation => &module.instances,
        };
        for name in names {
            if module.context.contains_key(name) {
                continue;
            }
            if let Next::Instantiation = next
                && module
                    .internal_instances
                    .iter()
                    .any(|(seen, internal)| seen == name && *internal)
            {
                continue;
            }
            return Some((name.clone(), current, next));
        }
        let resolved = module
            .extends
            .iter()
            .chain(&module.instances)
            .filter_map(|name| module.context.get(name));
        resolved
            .chain(&module.inner)
            .find_map(|&id| self.unresolved(id, next, visited))
    }

    /// `getModulesIndirectlyExtending`: `module` and every module that extends it, directly or
    /// through others
    pub(super) fn modules_extending(&self, module: ModId) -> Vec<ModId> {
        let mut extenders = vec![module];
        let mut i = 0;
        while i < extenders.len() {
            let target = extenders[i];
            for (id, candidate) in self.mods.iter().enumerate() {
                let extends_target = candidate
                    .extends
                    .iter()
                    .any(|name| candidate.context.get(name) == Some(&target));
                if extends_target && !extenders.contains(&id) {
                    extenders.push(id);
                }
            }
            i += 1;
        }
        extenders
    }

    /// `resolveNamesBetweenModuleAndExtention`: the EXTENDS and INSTANCE names of `module` and
    /// its inner modules that name an inner module of an extended file's outermost module
    /// denote that inner module
    pub(super) fn bind_extended_inner_modules(&mut self, module: ModId, extendee_root: ModId) {
        let extendee_inner = self.mods[extendee_root].inner.clone();
        let names: Vec<Rc<str>> = self.mods[module]
            .extends
            .iter()
            .chain(&self.mods[module].instances)
            .cloned()
            .collect();
        for name in names {
            if let Some(&inner) = extendee_inner
                .iter()
                .find(|&&inner| self.mods[inner].name == name)
            {
                bind_if_not_bound(&mut self.mods[module].context, &name, inner);
            }
        }
        for inner in self.mods[module].inner.clone() {
            self.bind_extended_inner_modules(inner, extendee_root);
        }
    }
}
