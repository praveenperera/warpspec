//! The definitions of a LET and the frame they share

use super::java::java_def_body;
use super::{LocalEntry, Resolver, mk, unqualified};
use crate::hir::{BuiltinId, Expr, ExprKind, JavaNative, LetDef, LetGroup};
use crate::overrides::StartupLiteral;
use std::rc::Rc;
use std::sync::Arc;
use warpspec_syntax::lower::{Ast, Def, InstanceRole};

impl<'a> Resolver<'a> {
    pub(super) fn let_in(&mut self, defs: &[Arc<Def>], body: &Ast) -> Expr {
        let mut names: Vec<(String, LocalEntry)> = Vec::with_capacity(defs.len());
        let mut overrides: Vec<Option<Expr>> = Vec::with_capacity(defs.len());
        for d in defs {
            let arities: Rc<[u32]> = d.op_arity.iter().map(|&a| a as u32).collect();
            let wrapped = d.is_wrapped();
            let branched = self.branched.of(d);
            let origin = d.origin.as_ref().map(|from| (&from.module, &from.name));
            let (entry, override_body) = match origin {
                Some((om, on))
                    if self.g.cfg_overrides.contains(&(None, on.clone()))
                        || self
                            .g
                            .cfg_overrides
                            .contains(&(Some(om.clone()), on.clone())) =>
                {
                    let why: Arc<str> = Arc::from(format!(
                        "{om}!{on} is overridden in the cfg, which the interpreter does not apply inside a LET INSTANCE"
                    ));
                    // refused only where referenced so unused LET INSTANCE bindings stay inert
                    (LocalEntry::LetRefused(why), Some(Expr::bool(false)))
                }
                // TLC's `eval` binds 0-arity LET definitions to their pure TLA+ bodies while
                // `getNextStates` skips that binding and dispatches through Java overrides;
                // refuse referenced 0-arity Java-overridden LET INSTANCE definitions cleanly so
                // neither expression nor action evaluation can diverge from TLC
                Some((om, on))
                    if arities.is_empty()
                        && java_def_body(self.g.library, om, on, &arities, false).is_some() =>
                {
                    let why: Arc<str> = Arc::from(format!(
                        "0-arity Java-overridden {om}!{on} inside a LET INSTANCE, where TLC's expression and action evaluators differ"
                    ));
                    (LocalEntry::LetRefused(why), Some(Expr::bool(false)))
                }
                // parameterized LET INSTANCE definitions dispatch through TLC's Java override
                // table
                Some((om, on)) if !arities.is_empty() => {
                    match java_def_body(self.g.library, om, on, &arities, false) {
                        Some(Expr {
                            kind: ExprKind::Unsupported(why),
                            ..
                        }) => {
                            if unqualified(&d.name) == on.as_str()
                                && let Some((op, n)) = JavaNative::of(om, on)
                                && n == arities.len()
                            {
                                (
                                    LocalEntry::LetNative {
                                        bi: BuiltinId::Java(op),
                                        arities,
                                        refusal: why,
                                    },
                                    // every reference is inlined or refused by LocalEntry::LetNative
                                    Some(Expr::bool(false)),
                                )
                            } else {
                                // every reference is refused by LocalEntry::LetRefused so unused
                                // LET INSTANCE bindings do not trip startup reachability
                                (LocalEntry::LetRefused(why), Some(Expr::bool(false)))
                            }
                        }
                        Some(body) => (
                            LocalEntry::LetDef {
                                arities,
                                wrapped,
                                native: true,
                                branched,
                            },
                            Some(body),
                        ),
                        None => (
                            LocalEntry::LetDef {
                                arities,
                                wrapped,
                                native: false,
                                branched,
                            },
                            None,
                        ),
                    }
                }
                _ => (
                    LocalEntry::LetDef {
                        arities,
                        wrapped,
                        native: false,
                        branched,
                    },
                    None,
                ),
            };
            names.push((d.name.clone(), entry));
            overrides.push(override_body);
        }
        self.push(names);
        let group: Vec<LetDef> = defs
            .iter()
            .zip(overrides)
            .map(|(d, override_body)| {
                let let_private = is_private(d.instance);
                let level_only = matches!(
                    d.instance,
                    InstanceRole::LetLevelOnly | InstanceRole::LetPrivateLevelOnly
                );
                let hir_instance = hir_role(d.instance);
                let params = self.branched.arities(d);
                let had_override = override_body.is_some();
                let (mut body, def_replaced) = if level_only {
                    (Expr::bool(false), false)
                } else {
                    let prev = self.hit_replace.replace(false);
                    let body = override_body.unwrap_or_else(|| self.body(d));
                    let def_replaced = self.hit_replace.get();
                    self.hit_replace.set(prev || def_replaced);
                    (body, def_replaced)
                };
                body.let_private = let_private;
                if level_only || (!let_private && had_override) {
                    let saved_hit = self.hit_replace.replace(false);
                    let saved_refused = self.refused.take();
                    let lvl = self.body(d);
                    self.hit_replace.set(saved_hit);
                    self.refused = saved_refused;
                    body.level_body = Some(Box::new(lvl));
                }
                LetDef {
                    name: d.name.clone(),
                    literal_body: StartupLiteral::of(&d.body).is_some(),
                    params,
                    body,
                    memo: false,
                    uses_cfg_replace: def_replaced,
                    recursive: d.in_recursive
                        || (d.name.ends_with(warpspec_syntax::lower::FUNCTION_APP)
                            && warpspec_syntax::lower::pinst::mentions(&d.body, &d.name)),
                    instance: hir_instance,
                    evaluated_as: None,
                }
            })
            .collect();
        let body = self.b(body);
        let mut group = LetGroup { defs: group };
        self.branched_copies(defs, &mut group);
        self.frames.pop();
        for d in &mut group.defs {
            d.memo = d.memo_with(|_| false);
        }
        mk(ExprKind::Let(Box::new(group), body))
    }

    /// Adds to the group of `defs` the copies of its operators an ENABLED inside their scope
    /// applies, each read as that ENABLED reads it ([`Resolver::operator_slot`])
    fn branched_copies(&mut self, defs: &[Arc<Def>], group: &mut LetGroup) {
        let (fresh, branch) = (self.fresh.clone(), self.branch);
        let mut done = 0;
        while let Some(copy) = self
            .frames
            .last()
            .and_then(|f| f.branched.get(done))
            .cloned()
        {
            done += 1;
            let d = &defs[copy.of as usize];
            self.fresh = copy.fresh;
            self.enter_branch();
            let prev = self.hit_replace.replace(false);
            let mut body = self.body(d);
            let uses_cfg_replace = self.hit_replace.get();
            self.hit_replace.set(prev || uses_cfg_replace);
            body.let_private = is_private(d.instance);
            let of = &group.defs[copy.of as usize];
            group.defs.push(LetDef {
                name: of.name.clone(),
                literal_body: of.literal_body,
                params: of.params.clone(),
                body,
                memo: false,
                uses_cfg_replace,
                recursive: of.recursive,
                instance: of.instance,
                evaluated_as: of.params.is_empty().then_some(copy.of),
            });
        }
        self.fresh = fresh;
        self.branch = branch;
    }
}

/// Whether only the expansion of a LET INSTANCE names a definition of this role
fn is_private(role: InstanceRole) -> bool {
    matches!(
        role,
        InstanceRole::Substitution
            | InstanceRole::LetPrivate
            | InstanceRole::LetPrivateSubstituted
            | InstanceRole::LetPrivateLevelOnly
    )
}

/// The role a LET definition of this role keeps once resolved
fn hir_role(role: InstanceRole) -> InstanceRole {
    match role {
        InstanceRole::LetPrivate
        | InstanceRole::LetLevelOnly
        | InstanceRole::LetPrivateLevelOnly => InstanceRole::Plain,
        InstanceRole::LetPrivateSubstituted => InstanceRole::SubstitutedCopy,
        other => other,
    }
}
