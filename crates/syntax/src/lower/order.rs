//! Which modules a module instantiates, and the order TLC computes the definitions it copies in

use super::tree::{Ast, Decl, Def, Module};
use super::walk::children;
use std::collections::HashMap;
use std::sync::Arc;

impl Module {
    /// Every module name instantiated by this module, at top level or inside a `LET`
    pub fn instantiated_modules(&self) -> Vec<&str> {
        fn walk<'a>(a: &'a Ast, out: &mut Vec<&'a str>) {
            if let Ast::LetInstance(inst, _) = a {
                out.push(&inst.module);
            }
            for c in children(a) {
                walk(c, out);
            }
        }
        let mut out: Vec<&str> = self.instances.iter().map(|i| i.module.as_str()).collect();
        for d in &self.defs {
            walk(&d.body, &mut out);
        }
        for a in &self.assumes {
            walk(&a.expr, &mut out);
        }
        for i in &self.instances {
            for (_, e) in &i.subs {
                walk(e, &mut out);
            }
        }
        out
    }
}

impl Module {
    /// Record the declaration position before appending an expansion. Scope resolution
    /// still uses the contiguous copy ranges, but TLC evaluates copies in source order
    pub fn record_instance_order(
        &mut self,
        instance: usize,
        group: &[Module],
        copies: &[Arc<Def>],
        prefix: &str,
    ) {
        // ModuleNode.processConstantDefns also processes parameter-free modules in
        // module-table order. A bare instance reuses their values; a named one does not
        fn draws(a: &Ast) -> bool {
            matches!(a, Ast::Ident(n) | Ast::Apply(n, _) if n.rsplit('!').next() == Some("RandomElement"))
                || children(a).into_iter().any(draws)
        }
        self.independent_draws |= group.iter().any(|m| {
            m.independent_draws
                || (m.constants.is_empty()
                    && m.variables.is_empty()
                    && m.defs.iter().any(|d| draws(&d.body)))
        });
        if self.instance_order.is_empty() {
            let positions: HashMap<_, _> = self
                .decls
                .iter()
                .enumerate()
                .filter_map(|(i, d)| match d {
                    Decl::Sym { name, .. } => Some((name.as_str(), i)),
                    Decl::Instance { .. } => None,
                })
                .collect();
            self.instance_order = self
                .defs
                .iter()
                .map(|d| {
                    Some((
                        positions
                            .get(d.name.as_str())
                            .copied()
                            .unwrap_or(usize::MAX),
                        0,
                    ))
                })
                .collect();
        }
        let at = self
            .decls
            .iter()
            .enumerate()
            .filter(|(_, d)| matches!(d, Decl::Instance { .. }))
            .nth(instance)
            .map_or(usize::MAX, |(i, _)| i);
        // LOCAL operators remain callable from the copied bodies, but SANY does not
        // export them or the synthetic WITH bindings as definitions of the caller
        let exported: HashMap<_, _> = group
            .iter()
            .flat_map(|m| {
                let local: std::collections::HashSet<_> = m
                    .decls
                    .iter()
                    .filter_map(|d| match d {
                        Decl::Sym {
                            name, local: true, ..
                        } => Some(name.as_str()),
                        _ => None,
                    })
                    .collect();
                m.startup_defs()
                    .into_iter()
                    .filter(move |d| !local.contains(d.name.as_str()))
            })
            .enumerate()
            .map(|(i, d)| (d.name.as_str(), i))
            .collect();
        self.instance_order.extend(copies.iter().map(|d| {
            let name = d.name.strip_prefix(prefix)?;
            exported.get(name).map(|&i| (at, i))
        }));
    }

    /// Operator definitions in TLC's startup evaluation order
    pub fn startup_defs(&self) -> Vec<&Arc<Def>> {
        let mut defs: Vec<_> = self.defs.iter().enumerate().collect();
        if !self.instance_order.is_empty() {
            defs.retain(|(i, _)| !matches!(self.instance_order.get(*i), Some(None)));
            defs.sort_by_key(|(i, _)| {
                self.instance_order
                    .get(*i)
                    .copied()
                    .flatten()
                    .unwrap_or((usize::MAX, 0))
            });
        }
        defs.into_iter().map(|(_, d)| d).collect()
    }
}
