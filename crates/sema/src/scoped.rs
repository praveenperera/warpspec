//! The cfg's module-scoped replacements (`X <-[M] Y`) applied once to the lowered modules, as
//! TLC's `SpecProcessor.processModuleOverrides` installs them
//!
//! [`SpecProcessor`] picks the winning override of each body. A definition reads the override of
//! the outermost body it reads that holds one, so one scoped to a module reaches every module
//! and INSTANCE copy sharing that body, a named instance's `I!Op` included. A body no loaded
//! definition holds, such as a standard operator's, is read as the replacement wherever a
//! module sharing its declaration names it, ASSUMEs included, unless an unscoped override of
//! that declaration, which TLC's lookup reads first, holds it

use std::collections::HashSet;
use std::sync::Arc;

use warpspec_syntax::lower::{Ast, Def, InstanceRole, Module, rename};

use crate::cfg::{CfgBase, ScopedValue};
use crate::scopes::{DeclId, Node, Scopes};
use crate::spec_processor::{OverrideEntry, OverrideKind, SpecProcessor};

/// The winning module-scoped override of each body, in cfg order
pub struct ScopedOverrides {
    winners: Vec<(DeclId, OverrideEntry)>,
}

impl ScopedOverrides {
    /// The module-scoped overrides `cfg` and `scoped_values` give, each body's winner picked by
    /// TLC's precedence; `Err` where TLC's choice depends on SANY's module-list order
    pub fn new(
        scopes: &Scopes<'_>,
        cfg: &CfgBase,
        scoped_values: &[ScopedValue],
    ) -> Result<Self, String> {
        let processor = SpecProcessor::new(scopes, cfg, scoped_values)?;
        let mut winners: Vec<(DeclId, OverrideEntry)> = processor
            .scoped_body_winners()
            .iter()
            .map(|(decl, entry)| (decl.clone(), entry.clone()))
            .collect();
        winners.sort_by_key(|(_, entry)| entry.order);
        Ok(ScopedOverrides { winners })
    }

    /// Whether the cfg scopes no override to a module
    pub fn is_empty(&self) -> bool {
        self.winners.is_empty()
    }

    /// Whether a scoped replacement wins the body module `module`'s `name` reads, which TLC
    /// installs after every scoped value, so a value scoped to the same body is never read
    pub fn replaces(&self, scopes: &Scopes<'_>, module: &str, name: &str) -> bool {
        scopes.body_layers(module, name).iter().any(|l| {
            self.winners
                .iter()
                .any(|(w, e)| w == l && matches!(e.kind, OverrideKind::Replace(_)))
        })
    }

    /// The override the definition `d` of module `md` reads: that of the outermost body it
    /// reads that holds one
    pub fn winner(&self, md: &Module, d: &Def) -> Option<&OverrideEntry> {
        body_layers(md, d)
            .iter()
            .find_map(|l| self.winners.iter().find(|(w, _)| w == l))
            .map(|(_, e)| e)
    }

    /// Replaces the body of every definition a module-scoped `X <-[M] Y` reaches by `Y` (applied
    /// to the definition's parameters), and every use of a standard operator such an override
    /// replaces by `Y` in the modules sharing its body. `unscoped` names the declarations an
    /// unscoped override sets, which TLC's lookup reads before any body. `Err` says why the
    /// replacement cannot be installed as TLC installs it
    pub fn apply_replacements(
        &self,
        modules: &mut [Module],
        scopes: &Scopes<'_>,
        unscoped: &HashSet<String>,
    ) -> Result<(), String> {
        let mut applied = vec![false; self.winners.len()];
        for md in modules.iter_mut() {
            for j in 0..md.defs.len() {
                let d = md.defs[j].clone();
                let layers = body_layers(md, &d);
                let Some(k) = layers
                    .iter()
                    .find_map(|l| self.winners.iter().position(|(w, _)| w == l))
                else {
                    continue;
                };
                applied[k] = true;
                let entry = &self.winners[k].1;
                let OverrideKind::Replace(by) = &entry.kind else {
                    continue;
                };
                let module = entry.module.as_deref().unwrap_or("");
                if d.params.iter().any(|p| p == by) {
                    return Err(format!(
                        "CONSTANT {} <-[{module}] {by}: {} binds {by} itself",
                        entry.name, d.name
                    ));
                }
                let body = if d.params.is_empty() {
                    Ast::Ident(by.clone())
                } else {
                    Ast::Apply(
                        by.clone(),
                        d.params.iter().map(|p| Ast::Ident(p.clone())).collect(),
                    )
                };
                md.defs[j] = with_body(&d, body);
            }
        }
        for ((layer, entry), applied) in self.winners.iter().zip(applied) {
            let OverrideKind::Replace(by) = &entry.kind else {
                continue;
            };
            let from = match &layer.at {
                Node::Written(e) | Node::Copied { from: e, .. } => e,
            };
            if applied || !scopes.standard_module(from) {
                continue;
            }
            // every module whose scope reads this standard body sees the scoped override,
            // unless its declaration is the root's and an unscoped override sits on it
            let shadowed = unscoped
                .contains(&entry.name)
                .then(|| scopes.root_node(&entry.name))
                .flatten();
            let module = entry.module.as_deref().unwrap_or("");
            rename_standard_uses(
                modules,
                scopes,
                layer,
                shadowed.as_ref(),
                (module, &entry.name, by),
            )?;
        }
        Ok(())
    }
}

/// The module and name the definition `d` of module `md` was written as
pub fn written_as(md: &Module, d: &Def) -> (String, String) {
    match md.origins.get(&d.name) {
        Some((om, on)) => (om.clone(), on.clone()),
        None => (md.name.clone(), d.name.clone()),
    }
}

/// The bodies the definition `d` of module `md` reads, outermost first: one a substituting
/// bare INSTANCE wrapped it in, each such INSTANCE's in turn, then the one its module wrote.
/// TLC's lookup takes the override of the first that holds one
pub fn body_layers(md: &Module, d: &Def) -> Vec<DeclId> {
    let (from, name) = written_as(md, d);
    let mut layers = vec![DeclId {
        name: name.clone(),
        at: Node::Written(from.clone()),
    }];
    for by in md.wrapped_by.get(&d.name).into_iter().flatten() {
        layers.push(DeclId {
            name: name.clone(),
            at: Node::Copied {
                by: by.clone(),
                from: from.clone(),
            },
        });
    }
    layers.reverse();
    layers
}

fn with_body(d: &Def, body: Ast) -> Arc<Def> {
    Arc::new(Def {
        name: d.name.clone(),
        params: d.params.clone(),
        op_arity: d.op_arity.clone(),
        body,
        in_recursive: d.in_recursive,
        instance: d.instance,
        origin: d.origin.clone(),
    })
}

/// Renames the uses of the standard operator `x` in every module sharing its overridden body
/// `body` (but those whose declaration is `shadowed`) to `y`, as `x <-[m] y` makes TLC read y
/// there: a standard operator's own declaration is no definition, so its uses are what the
/// override reaches
fn rename_standard_uses(
    modules: &mut [Module],
    scopes: &Scopes<'_>,
    body: &DeclId,
    shadowed: Option<&DeclId>,
    (m, x, y): (&str, &str, &str),
) -> Result<(), String> {
    let sharing = scopes.sharing_body(body, shadowed);
    let err = |w: String| format!("CONSTANT {x} <-[{m}] {y}: {w}");
    for md in modules.iter_mut() {
        for j in 0..md.defs.len() {
            let d = md.defs[j].clone();
            if d.instance == InstanceRole::BuiltinCopy {
                continue;
            }
            let (om, on) = written_as(md, &d);
            if crate::overrides::bypasses_body(&om, &on, d.params.len()) || !sharing.contains(&om) {
                continue;
            }
            if d.params.iter().any(|p| p == x || p == y) {
                return Err(err(format!("{} binds {x} or {y} itself", d.name)));
            }
            md.defs[j] = with_body(&d, rename(&d.body, x, y).map_err(err)?);
        }
        if sharing.contains(&md.name) {
            for a in &mut md.assumes {
                a.expr = rename(&a.expr, x, y).map_err(err)?;
            }
        }
    }
    Ok(())
}
