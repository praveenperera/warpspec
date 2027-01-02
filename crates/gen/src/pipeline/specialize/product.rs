//! The set of states an Init conjunction of memberships gives, kept as a product

use std::collections::HashMap;

use warpspec_sema::evaluation::Entry;
use warpspec_sema::hir::{Expr, ExprId, ExprKind};
use warpspec_sema::startup::CompilerInput;
use warpspec_value::canon::{CanonValue, Node};

use super::super::analysis::kept_domain;
use super::super::core_ir::{Action, Domain, Generated, IterPlan, Judge, LoopPlan};
use super::super::types::CoreVal;
use super::roots::InitTest;
use super::{Binding, Mode, R, Spec, St, value};

/// The domain startup kept of each recursive function, by the set expression it evaluated. TLC
/// never evaluates that expression again
pub(super) fn kept_domains(input: &CompilerInput<'_>) -> HashMap<ExprId, CanonValue> {
    let mut kept = HashMap::new();
    for (id, op) in input.program.ops.iter() {
        if op.rec_fn
            && let ExprKind::FuncCons(binds, _) = &op.body.kind
            && let [b] = binds.as_slice()
            && let Some(domain) = kept_domain(input, id)
        {
            kept.insert(b.set.id(), domain);
        }
    }
    kept
}

impl<'a> Spec<'a> {
    /// Fold a bounded product followed by a universal conjunction. Require
    /// the ordinary Init walk to prove the prefix assigns every slot once
    /// from independent, ordered sets. Once bound, TLC tests the remainder
    /// as a value, so each successful tuple contributes exactly one state.
    pub(super) fn product(&mut self, init: &'a Expr) -> R<Option<Action>> {
        let ExprKind::And(parts) = &self.definition(init, Entry::Init)?.kind else {
            return Ok(None);
        };
        let [prefix, guard] = parts.as_slice() else {
            return Ok(None);
        };
        let ExprKind::Quant(true, binds, body) = &self.definition(guard, Entry::Value)?.kind else {
            return Ok(None);
        };
        let ExprKind::And(tests) = &body.kind else {
            return Ok(None);
        };
        let mut st = St {
            mode: Mode::Init,
            primed: vec![None; self.vars()],
        };
        let product = self.trial(|s| s.action_root(prefix, &None, st.clone()))?;
        let mut at = &product;
        let mut bounds = Vec::new();
        while let Action::ForEach {
            plan: LoopPlan::Enumerate(plan),
            body,
        } = at
        {
            let [b] = plan.bounds.as_slice() else {
                return Ok(None);
            };
            let Domain::Set(CoreVal::Static(set)) = &b.domain else {
                return Ok(None);
            };
            let Node::Set(xs) = set.node() else {
                return Ok(None);
            };
            bounds.push((b, xs));
            at = body;
        }
        let Action::Generate(Generated::Complete {
            state,
            judge: Judge::Keep,
        }) = at
        else {
            return Ok(None);
        };
        if bounds.len() != state.len() {
            return Ok(None);
        }
        // The innermost loop changes fastest. Its accepted subsets are
        // shared across outer rows, without changing their enumeration order.
        let mut size = 1usize;
        let mut axes = Vec::new();
        for (bound, xs) in bounds.into_iter().rev() {
            let Some(i) = state
                .iter()
                .position(|v| matches!(v, CoreVal::Dynamic(t, _) if *t == bound.elem))
            else {
                return Ok(None);
            };
            axes.push((i, xs, size));
            size = size.saturating_mul(xs.len());
        }
        // At most twice the Init walk's output limit in candidate tuples.
        if size <= 1 || size > 1 << 21 {
            return Ok(None);
        }
        let (last, members, _) = axes[0];
        self.open();
        let domains = self.bind_domains(binds, &None, &st, Some(guard.id()))?;
        let Some(sets) = value::static_domains(&domains) else {
            return Ok(None);
        };
        let mut checks = Vec::new();
        for ctx in self.contexts(&sets)? {
            let env = self.bind_context(binds, &ctx, &None, Some(guard.id()))?;
            self.charge(tests.len())?;
            checks.extend(tests.iter().map(|expr| InitTest {
                expr,
                env: env.clone(),
                tables: Vec::new(),
            }));
        }
        if !self.close().is_empty() || size.saturating_mul(checks.len()) > 1 << 25 {
            return Ok(None);
        }
        let mut rows = Vec::new();
        let mut digits = vec![0; state.len()];
        let mut sets: HashMap<Vec<CanonValue>, CanonValue> = HashMap::new();
        for start in (0..size).step_by(members.len()) {
            for &(i, xs, stride) in &axes[1..] {
                let n = (start / stride) % xs.len();
                digits[i] = n * stride;
                st.primed[i] = Some(Binding::Stored.bind(CoreVal::Static(xs[n].clone()), 0));
            }
            let mut accepted = Vec::new();
            'member: for (n, member) in members.iter().enumerate() {
                self.control.tick()?;
                digits[last] = n;
                st.primed[last] = Some(Binding::Stored.bind(CoreVal::Static(member.clone()), 0));
                for test in &mut checks {
                    if !test.holds(self, &st, &digits)? {
                        continue 'member;
                    }
                }
                accepted.push(member.clone());
            }
            if accepted.is_empty() {
                continue;
            }
            self.charge(state.len() + 2)?;
            let set = match sets.entry(accepted) {
                std::collections::hash_map::Entry::Occupied(e) => e.get().clone(),
                std::collections::hash_map::Entry::Vacant(e) => {
                    self.charge(e.key().len())?;
                    let Ok(set) = self.tree.set(e.key().clone()) else {
                        return Ok(None);
                    };
                    e.insert(set).clone()
                }
            };
            let (bound, val) = self.bound(Domain::Set(CoreVal::Static(set)));
            let mut state: Vec<_> = st
                .primed
                .iter()
                .flatten()
                .map(|x| x.value.clone())
                .collect();
            state[last] = val;
            rows.push(Action::ForEach {
                plan: LoopPlan::Enumerate(IterPlan {
                    bounds: vec![bound],
                }),
                body: Box::new(Action::Generate(Generated::Complete {
                    state,
                    judge: Judge::Keep,
                })),
            });
        }
        Ok(Some(Action::Choose(rows)))
    }
}
