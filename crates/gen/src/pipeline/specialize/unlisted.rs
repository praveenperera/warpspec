//! Values that hold a set TLC cannot list
//!
//! TLC keeps `SUBSET S`, `Nat` and their like unlisted until something walks them. A step may
//! assign one to a variable: TLC counts the successor, tests each `CONSTRAINT` and
//! `ACTION_CONSTRAINT` on it, and fails only as it lists the variable's value to fingerprint
//! the state. No stored form holds such a value, so the path keeps the error in its place
//! ([`Binding::Unlisted`]) and the candidate raises it last
//! ([`Judge::Unlisted`](crate::pipeline::core_ir::Judge::Unlisted)). A path that reads the
//! variable declines, and an `ENABLED`, which fingerprints nothing, finds its witness

use std::rc::Rc;

use warpspec_sema::hir::{Bind, BuiltinId, Expr, ExprId, ExprKind, VarId};
use warpspec_sema::startup::StateAdmission;
use warpspec_value::canon::CanonValue;

use super::action::Cont;
use super::env::{Bound, Callable, Env, lookup};
use super::{Binding, Halt, MAX_UNROLL, Mode, R, Spec, St, static_bool, static_int, unsupported};
use crate::pipeline::DeclineRule;
use crate::pipeline::core_ir::{Action, CoreVal};

/// TLC's error for listing one of them
#[derive(Clone)]
pub(super) struct Unlisted {
    pub(super) message: Rc<str>,
    pub(super) at: ExprId,
}

/// The most members a set may have for TLC to list its subsets, which `SubsetValue.size`
/// counts in 32 bits under either integer policy
const LISTED_BASE: usize = i32::MAX.ilog2() as usize;

/// Where in an assigned value an expression stands
#[derive(Clone, Copy, PartialEq, Eq)]
enum Place {
    /// It is the whole value, so the walk can take each arm of an `IF` apart
    Whole,
    /// It is a part of the value
    Part,
}

/// What to do with the form an expression names, in the environment it is written in
type Visit<'f, 'a, T> = &'f mut dyn FnMut(&mut Spec<'a>, &'a Expr, &Env<'a>) -> R<Option<T>>;

impl<'a> Spec<'a> {
    /// What TLC fails to list in the value of `rhs`, which a path that takes some arm of an
    /// `IF` assigns a variable. None where the walk assigns the value as it is
    pub(super) fn unlisted(
        &mut self,
        rhs: &'a Expr,
        env: &Env<'a>,
        st: &St<'a>,
    ) -> R<Option<Unlisted>> {
        // Init packs its states before the search, a VIEW fingerprints its own value, a random
        // walk fingerprints nothing and goes on from the state, and a GPU trace has no record of
        // an error met on a successor it cannot store
        if !st.mode.action()
            || self.input.request.target().is_gpu()
            || self.input.plan.view.is_some()
            || self.input.config.admission == StateAdmission::RandomWalk
            || self.effects_of(rhs, env).any()
        {
            return Ok(None);
        }
        self.proved(|s| s.unlisted_in(rhs, env, st, Place::Whole))
    }

    /// Declines where a check TLC makes on a successor the constraints prune reads a variable of
    /// `candidate` that holds a set TLC cannot list: the search asks it of the stored state,
    /// which holds another value in the set's place
    pub(super) fn checks_read_no_unlisted(&mut self, candidate: &St<'a>) -> R<()> {
        let checks = &self.input.checks;
        if checks.constraints.is_empty() && checks.action_constraints.is_empty() {
            return Ok(());
        }
        let invariants = checks.invariants.iter().map(|c| (c.expr, Mode::Candidate));
        let properties = checks.action.iter().map(|c| (c.expr, Mode::Step));
        for (check, mode) in invariants.chain(properties) {
            let st = St {
                mode,
                primed: candidate.primed.clone(),
            };
            // a read under a condition leaves a trap there and no decline, so ask what was read
            let reads = self.trial(|s| {
                let (walked, reads) = s.track_primed_reads(|s| {
                    s.truth(check, &None, &st, "a check of a pruned state")
                });
                match walked {
                    Ok(_) | Err(Halt::Fails(_)) => Ok(reads),
                    Err(h @ (Halt::Decline(_) | Halt::Halted(_))) => Err(h),
                }
            })?;
            let held = |i: usize| st.primed[i].as_ref().is_some_and(|x| x.unlisted());
            if reads.slots().any(held) {
                return unsupported(
                    DeclineRule::LazyValue,
                    "a check of a pruned state that reads a set TLC cannot list",
                );
            }
        }
        Ok(())
    }

    /// The answer of a question about a walk, none where the walk would stop
    fn proved<T>(&mut self, f: impl FnOnce(&mut Self) -> R<Option<T>>) -> R<Option<T>> {
        match self.trial(f) {
            Err(Halt::Fails(_) | Halt::Decline(_)) => Ok(None),
            r @ (Ok(_) | Err(Halt::Halted(_))) => r,
        }
    }

    /// Runs `f` on the form `e` names through labels, definitions and arguments, none where
    /// that takes a recursive definition or an evaluated value
    fn form_of<T>(
        &mut self,
        e: &'a Expr,
        env: &Env<'a>,
        st: &St<'a>,
        f: Visit<'_, 'a, T>,
    ) -> R<Option<T>> {
        let (callee, args) = match &e.kind {
            ExprKind::Label(x) => return self.form_of(x, env, st, f),
            ExprKind::Let(g, body) => {
                let env = self.let_env(g, env);
                return self.form_of(body, &env, st, f);
            }
            ExprKind::Local(slot) => match lookup(env, *slot) {
                Some((Bound::Let(def), at)) if def.params.is_empty() => {
                    return match self.facts.recursion.local(def) {
                        None => self.unfold(|s| s.form_of(&def.body, &at, st, f)),
                        Some(_) => Ok(None),
                    };
                }
                Some((Bound::Lazy(arg), _)) => return self.form_of(arg.expr, &arg.env, st, f),
                Some((Bound::Let(_) | Bound::Op(_) | Bound::Val(_), _)) | None => return Ok(None),
            },
            ExprKind::Call(op, args) => (Callable::Global(*op), args),
            ExprKind::CallLocal(slot, args) => match lookup(env, *slot) {
                Some((Bound::Let(def), at)) => (Callable::Let(def, at), args),
                Some((Bound::Op(c), _)) => (c, args),
                Some((Bound::Lazy(_) | Bound::Val(_), _)) | None => return Ok(None),
            },
            _ => return f(self, e, env),
        };
        if self.recursion_plan(&callee).is_some() {
            return Ok(None);
        }
        self.called(&callee, args, env, st, |s, body, env| {
            s.form_of(body, env, st, f)
        })
    }

    fn unlisted_in(
        &mut self,
        e: &'a Expr,
        env: &Env<'a>,
        st: &St<'a>,
        place: Place,
    ) -> R<Option<Unlisted>> {
        self.form_of(e, env, st, &mut |s, e, env| {
            let endless = |message: &str| {
                Ok(Some(Unlisted {
                    message: message.into(),
                    at: e.id(),
                }))
            };
            match &e.kind {
                ExprKind::If(_, a, b) if place == Place::Whole => {
                    match s.unlisted_in(a, env, st, place)? {
                        Some(u) => Ok(Some(u)),
                        None => s.unlisted_in(b, env, st, place),
                    }
                }
                ExprKind::Builtin(BuiltinId::Subset, args) => {
                    let [base] = args.as_slice() else {
                        return Ok(None);
                    };
                    if let Some(u) = s.unlisted_in(base, env, st, Place::Part)? {
                        return Ok(Some(u));
                    }
                    let CoreVal::Static(base) = s.value(base, env, st)? else {
                        return Ok(None);
                    };
                    if s.set_members(&base, Some(e.id()))?.len() <= LISTED_BASE {
                        return Ok(None);
                    }
                    endless(&format!(
                        "Overflow when computing the number of elements in SUBSET {base}: TLC's \
                         integers are 32-bit"
                    ))
                }
                ExprKind::Builtin(BuiltinId::Nat, _) => {
                    endless("TLC has found a state in which the value of a variable contains Nat")
                }
                ExprKind::Builtin(BuiltinId::IntSet, _) => {
                    endless("TLC has found a state in which the value of a variable contains Int")
                }
                ExprKind::Builtin(BuiltinId::Strings, _) => endless(
                    "TLC has found a state in which the value of a variable contains STRING",
                ),
                ExprKind::Builtin(BuiltinId::Seq, args) => {
                    for x in args {
                        s.value(x, env, st)?;
                    }
                    endless("TLC has found a state in which the value of a variable contains Seq")
                }
                ExprKind::Builtin(BuiltinId::Range, args) => {
                    let [lo, hi] = args.as_slice() else {
                        return Ok(None);
                    };
                    let [lo, hi] = [s.value(lo, env, st)?, s.value(hi, env, st)?];
                    let (Some(lo), Some(hi)) = (static_int(&lo), static_int(&hi)) else {
                        return Ok(None);
                    };
                    if i64::from(hi) - i64::from(lo) < i64::from(i32::MAX) {
                        return Ok(None);
                    }
                    endless(&format!(
                        "Size of interval value exceeds the maximum representable size \
                         (32bits): {lo}..{hi}."
                    ))
                }
                // one member is listed without comparing it with another
                ExprKind::SetEnum(xs) if xs.len() == 1 => {
                    s.unlisted_in(&xs[0], env, st, Place::Part)
                }
                ExprKind::Tuple(xs) => s.unlisted_part(xs.iter(), env, st),
                ExprKind::Record(fields) => s.unlisted_part(fields.iter().map(|(_, x)| x), env, st),
                _ => Ok(None),
            }
        })
    }

    fn unlisted_part(
        &mut self,
        parts: impl Iterator<Item = &'a Expr>,
        env: &Env<'a>,
        st: &St<'a>,
    ) -> R<Option<Unlisted>> {
        for x in parts {
            if let Some(u) = self.unlisted_in(x, env, st, Place::Part)? {
                return Ok(Some(u));
            }
        }
        Ok(None)
    }

    /// Assigns `v` the value of `rhs`, which [`Self::unlisted`] found TLC cannot list on some
    /// path, and walks on with `k`
    pub(super) fn assign_unlisted(
        &mut self,
        v: VarId,
        rhs: &'a Expr,
        env: &Env<'a>,
        k: &Rc<Cont<'a>>,
        st: &St<'a>,
    ) -> R<Option<Action>> {
        self.form_of(rhs, env, st, &mut |s, e, env| {
            if let ExprKind::If(c, a, b) = &e.kind {
                let c = s.truth(c, env, st, "an IF condition")?;
                let arm = |s: &mut Self, x| s.assign_rhs(v, x, env, k.clone(), st.clone());
                return match static_bool(&c) {
                    Some(true) => arm(s, a),
                    Some(false) => arm(s, b),
                    None => Ok(Action::If {
                        cond: c,
                        then: Box::new(s.branch(|s| arm(s, a))?),
                        els: Box::new(s.branch(|s| arm(s, b))?),
                    }),
                }
                .map(Some);
            }
            let Some(u) = s.unlisted(e, env, st)? else {
                return Ok(None);
            };
            s.listed_parts(e, env, st)?;
            let held = CoreVal::Static(s.tree.bool(false));
            s.assign(v, held, &Binding::Unlisted(u), k.clone(), st.clone())
                .map(Some)
        })
    }

    /// Evaluates the parts of `e` that TLC lists, which fail as TLC builds the value and so
    /// before it counts the successor
    fn listed_parts(&mut self, e: &'a Expr, env: &Env<'a>, st: &St<'a>) -> R<()> {
        self.form_of(e, env, st, &mut |s, e, env| {
            let parts: Vec<&'a Expr> = match &e.kind {
                ExprKind::SetEnum(xs) | ExprKind::Tuple(xs) => xs.iter().collect(),
                ExprKind::Record(fields) => fields.iter().map(|(_, x)| x).collect(),
                ExprKind::Builtin(BuiltinId::Seq, xs) => xs.iter().collect(),
                _ => Vec::new(),
            };
            for x in parts {
                match s.proved(|s| s.unlisted_in(x, env, st, Place::Part))? {
                    Some(_) => s.listed_parts(x, env, st)?,
                    None => {
                        s.value(x, env, st)?;
                    }
                }
            }
            Ok(Some(()))
        })
        .map(|_| ())
    }

    /// `CHOOSE x \in SUBSET S : P` where `S` has too many subsets to list here and the members
    /// TLC tests up to the first that holds fold: by size, then in the order of their members
    pub(super) fn first_subset(
        &mut self,
        b: &'a Bind,
        body: &'a Expr,
        env: &Env<'a>,
        st: &St<'a>,
    ) -> R<Option<CanonValue>> {
        if [&b.set, body].map(|e| self.effects_of(e, env).any()) != [false; 2] {
            return Ok(None);
        }
        self.proved(|s| {
            let base = s.form_of(&b.set, env, st, &mut |s, e, env| {
                let ExprKind::Builtin(BuiltinId::Subset, args) = &e.kind else {
                    return Ok(None);
                };
                let [base] = args.as_slice() else {
                    return Ok(None);
                };
                Ok(match s.value(base, env, st)? {
                    CoreVal::Static(base) => Some(base),
                    CoreVal::Dynamic(..) => None,
                })
            })?;
            let Some(base) = base else {
                return Ok(None);
            };
            let id = Some(b.set.id());
            let members = s.set_members(&base, id)?.to_vec();
            if members.len() <= super::builtin::LISTED_POWER {
                return Ok(None);
            }
            for subset in by_size(&members).take(MAX_UNROLL) {
                let x = s.op(s.tree.set(subset), id)?;
                let at =
                    s.bind_context(std::slice::from_ref(b), std::slice::from_ref(&x), env, id)?;
                let holds = s.truth(body, &at, st, "a CHOOSE predicate")?;
                match static_bool(&holds) {
                    Some(true) => return Ok(Some(x)),
                    Some(false) => {}
                    None => return Ok(None),
                }
            }
            Ok(None)
        })
    }
}

/// The subsets of `members`, by size and then in the order of their members
fn by_size<T: Clone>(members: &[T]) -> impl Iterator<Item = Vec<T>> {
    let n = members.len();
    let mut at = Some(Vec::<usize>::new());
    std::iter::from_fn(move || {
        let now = at.take()?;
        let size = now.len();
        // the last member that can still move on takes the ones after it along
        at = match (0..size).rev().find(|&i| now[i] < n - size + i) {
            Some(i) => {
                let next = now[i] + 1;
                let moved = (0..size - i).map(|j| next + j);
                Some(now[..i].iter().copied().chain(moved).collect())
            }
            None if size < n => Some((0..=size).collect()),
            None => None,
        };
        Some(now.iter().map(|&i| members[i].clone()).collect())
    })
}

#[cfg(test)]
mod tests {
    use super::by_size;

    #[test]
    fn subsets_come_by_size_and_then_by_members() {
        let all: Vec<_> = by_size(&[1, 2, 3]).collect();
        let want: [&[i32]; 8] = [&[], &[1], &[2], &[3], &[1, 2], &[1, 3], &[2, 3], &[1, 2, 3]];
        assert_eq!(all, want);
        assert_eq!(by_size::<i32>(&[]).count(), 1);
        assert_eq!(by_size(&[0; 12]).count(), 1 << 12);
    }
}
