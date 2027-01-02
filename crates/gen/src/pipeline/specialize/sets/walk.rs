//! The members of a set too large to list, visited by nested loops in TLC's order
//!
//! TLC enumerates a set of functions, records or tuples with the last key varying fastest, which
//! is the order of the normalized set too, so an assignment and a quantifier meet the same one

use warpspec_sema::hir::{Bind, Expr, ExprId};
use warpspec_value::canon::{CanonValue, OpError, ops};

use super::super::action::choose;
use super::super::env::Env;
use super::super::value::static_domain;
use super::super::{
    Halt, MAX_UNROLL, Mode, R, Spec, St, members, static_int, too_large, unsupported,
};
use super::SetVal;
use crate::pipeline::DeclineRule;
use crate::pipeline::analysis::{LazyForm, SetClass};
use crate::pipeline::core_ir::{Action, CoreBinOp, CoreVal, Domain, IterPlan, LoopPlan};

/// What the walk does with a member
type Visit<'v, 'a> = &'v dyn Fn(&mut Spec<'a>, CoreVal) -> R<Action>;

/// What the walk does with the chosen member of each factor of a product, in the factors' order
type VisitRow<'v, 'a> = &'v dyn Fn(&mut Spec<'a>, Vec<CoreVal>) -> R<Action>;

impl SetVal<'_> {
    /// Whether [`Spec::each`] can visit its members one by one without listing them
    fn walks_apart(&self) -> bool {
        match self {
            SetVal::Sourced(inner) => inner.walks_apart(),
            SetVal::Interval(..)
            | SetVal::FuncSet(..)
            | SetVal::RecordSet(_)
            | SetVal::Subset(_) => true,
            SetVal::Product(factors) => !factors.is_empty(),
            SetVal::Value(_)
            | SetVal::Opaque
            | SetVal::Doubtful(_)
            | SetVal::Unsettled(_)
            | SetVal::Listed(_)
            | SetVal::Nat
            | SetVal::Int
            | SetVal::Strings
            | SetVal::Sequences(_)
            | SetVal::Union(_)
            | SetVal::Intersect(..)
            | SetVal::Difference(..)
            | SetVal::Filter { .. } => false,
        }
    }
}

/// The most members of a set whose subsets are listed
const LISTED_BASE: usize = MAX_UNROLL.ilog2() as usize;

impl SetVal<'_> {
    fn is_large_powerset(&self) -> bool {
        let base = match self {
            SetVal::Sourced(set) => return set.is_large_powerset(),
            SetVal::Subset(base) => base,
            _ => return false,
        };
        let size = match &**base {
            SetVal::Value(CoreVal::Static(set)) => members(set).map(|xs| xs.len()),
            SetVal::Interval(lo, hi) => (static_int(lo).zip(static_int(hi)))
                .and_then(|(lo, hi)| usize::try_from(i64::from(hi) - i64::from(lo) + 1).ok()),
            _ => None,
        };
        size.is_some_and(|size| size > LISTED_BASE)
    }
}

impl<'a> Spec<'a> {
    /// Whether the walk from `st` runs Init as a run does rather than listing its states
    pub(in crate::pipeline::specialize) fn runs_init(&self, st: &St) -> bool {
        st.mode == Mode::Init && self.regs.is_none()
    }

    /// Whether a run loops over sets in the walk from `st`
    pub(in crate::pipeline::specialize) fn loops_over_sets(&self, st: &St) -> bool {
        st.mode.action() || self.runs_init(st)
    }

    /// Visits the members of `set` in TLC's order
    pub(in crate::pipeline::specialize) fn each(
        &mut self,
        set: &SetVal<'a>,
        id: Option<ExprId>,
        visit: Visit<'_, 'a>,
    ) -> R<Action> {
        self.charge(1)?;
        match set {
            SetVal::Sourced(set) => self.each(set, id, visit),
            SetVal::Value(set) => {
                let set = self.enumerable(set.clone(), id)?;
                self.each_in(Domain::Set(set), visit)
            }
            SetVal::Listed(xs) => {
                let set = self.make_set(xs.clone(), id)?;
                self.each_in(Domain::Set(set), visit)
            }
            SetVal::Interval(lo, hi) => {
                let domain = self.walked_interval(lo.clone(), hi.clone(), id)?;
                self.each_in(domain, visit)
            }
            SetVal::FuncSet(keys, range) => {
                let keys = self.static_members(keys, id)?;
                let factors = vec![&**range; keys.len()];
                self.each_row(&factors, Vec::new(), id, &|s, row| {
                    let f = s.make_function(keys.iter().cloned().zip(row).collect(), id)?;
                    visit(s, f)
                })
            }
            SetVal::RecordSet(fields) => {
                let mut keys = Vec::with_capacity(fields.len());
                for (name, _) in fields.iter() {
                    keys.push(self.op(self.tree.str(name.clone()), id)?);
                }
                let factors: Vec<_> = fields.iter().map(|(_, set)| set).collect();
                self.each_row(&factors, Vec::new(), id, &|s, row| {
                    let f = s.make_function(keys.iter().cloned().zip(row).collect(), id)?;
                    visit(s, f)
                })
            }
            SetVal::Product(factors) => {
                let factors: Vec<_> = factors.iter().collect();
                self.each_row(&factors, Vec::new(), id, &|s, row| {
                    let tuple = s.make_seq(row, id)?;
                    visit(s, tuple)
                })
            }
            SetVal::Subset(base) => {
                let base = self.static_members(base, id)?;
                self.each_subset(base, id, visit)
            }
            SetVal::Opaque
            | SetVal::Doubtful(_)
            | SetVal::Unsettled(_)
            | SetVal::Union(_)
            | SetVal::Intersect(..)
            | SetVal::Difference(..)
            | SetVal::Filter { .. } => unsupported(
                DeclineRule::LazyValue,
                "walking a set TLC keeps lazily inside another",
            ),
            SetVal::Nat | SetVal::Int | SetVal::Strings | SetVal::Sequences(_) => {
                unsupported(DeclineRule::LazyValue, "walking an infinite set")
            }
        }
    }

    /// The members of the domain of a set of functions or of the base of a powerset, in the
    /// order TLC ranks them
    fn static_members(&mut self, set: &SetVal<'a>, id: Option<ExprId>) -> R<Vec<CanonValue>> {
        let set = match set {
            SetVal::Sourced(set) => return self.static_members(set, id),
            SetVal::Value(set) => Domain::Set(set.clone()),
            SetVal::Interval(lo, hi) => self.walked_interval(lo.clone(), hi.clone(), id)?,
            SetVal::Opaque
            | SetVal::Doubtful(_)
            | SetVal::Unsettled(_)
            | SetVal::Listed(_)
            | SetVal::Nat
            | SetVal::Int
            | SetVal::Strings
            | SetVal::Sequences(_)
            | SetVal::Subset(_)
            | SetVal::FuncSet(..)
            | SetVal::RecordSet(_)
            | SetVal::Union(_)
            | SetVal::Intersect(..)
            | SetVal::Difference(..)
            | SetVal::Product(_)
            | SetVal::Filter { .. } => {
                return unsupported(
                    DeclineRule::LazyValue,
                    "walking a product of a set TLC keeps lazily",
                );
            }
        };
        match static_domain(&set).as_ref().and_then(members) {
            Some(xs) => Ok(xs),
            None => unsupported(
                DeclineRule::RuntimeOperand,
                "walking a product of a set known only at run time",
            ),
        }
    }

    /// Visits the rows of the product of `factors` that start with `row`, the last varying
    /// fastest
    fn each_row(
        &mut self,
        factors: &[&SetVal<'a>],
        row: Vec<CoreVal>,
        id: Option<ExprId>,
        visit: VisitRow<'_, 'a>,
    ) -> R<Action> {
        let Some((first, rest)) = factors.split_first() else {
            return visit(self, row);
        };
        self.each(first, id, &|s, x| {
            let mut row = row.clone();
            row.push(x);
            s.each_row(rest, row, id, visit)
        })
    }

    /// Visits the members of `domain`, a few known ones each in a region of its own
    fn each_in(&mut self, domain: Domain, visit: Visit<'_, 'a>) -> R<Action> {
        if let Some([set]) = self.unrolled(std::slice::from_ref(&domain)).as_deref() {
            let alts = (members(set).unwrap_or_default().into_iter())
                .map(|x| self.region(|s| visit(s, CoreVal::Static(x))))
                .collect::<R<Vec<_>>>()?;
            return Ok(choose(alts));
        }
        self.each_looped(domain, visit)
    }

    /// Visits the members of `domain` by one loop
    fn each_looped(&mut self, domain: Domain, visit: Visit<'_, 'a>) -> R<Action> {
        let (bound, x) = self.bound(domain);
        self.b.varies_in(bound.elem, self.frames.loops);
        let body = self.looped(|s| s.region(|s| visit(s, x)))?;
        Ok(Action::ForEach {
            plan: LoopPlan::Enumerate(IterPlan {
                bounds: vec![bound],
            }),
            body: Box::new(body),
        })
    }

    /// Visits the subsets of the sorted `base`, by size and then by the positions of their members,
    /// as `ops::subset` lists them
    fn each_subset(
        &mut self,
        base: Vec<CanonValue>,
        id: Option<ExprId>,
        visit: Visit<'_, 'a>,
    ) -> R<Action> {
        let n = base.len();
        if n <= LISTED_BASE {
            let base = self.op(self.tree.set(base), id)?;
            let all = self.op(ops::subset::<_, OpError>(self.tree, &base), id)?;
            return self.each_in(Domain::Set(CoreVal::Static(all)), visit);
        }
        let members = CoreVal::Static(self.op(self.tree.seq(base), id)?);
        let empty = CoreVal::Static(self.op(self.tree.set(Vec::new()), id)?);
        let empty = self.region(|s| visit(s, empty))?;
        let sizes = Domain::Interval {
            lo: self.int(1)?,
            hi: self.int(n)?,
        };
        let sized = self.each_looped(sizes, &|s, size| {
            s.each_pick(&members, n, &size, Vec::new(), id, visit)
        })?;
        Ok(choose(vec![empty, sized]))
    }

    /// Visits the subsets of `size` of the `n` `members` that start with those at the positions
    /// `picked`. A position past `size` takes the first again, which the set holds once
    fn each_pick(
        &mut self,
        members: &CoreVal,
        n: usize,
        size: &CoreVal,
        picked: Vec<CoreVal>,
        id: Option<ExprId>,
        visit: Visit<'_, 'a>,
    ) -> R<Action> {
        let at = picked.len() + 1;
        if at > n {
            let xs = (picked.into_iter())
                .map(|i| self.apply(members.clone(), i, id))
                .collect::<R<_>>()?;
            let set = self.make_set(xs, id)?;
            return visit(self, set);
        }
        // the last position that leaves room for the rest, by size
        let last = (1..=n)
            .map(|size| self.int(if at <= size { n - (size - at) } else { n }))
            .collect::<R<_>>()?;
        let last = self.make_seq(last, id)?;
        let last = self.apply(last, size.clone(), id)?;
        let (lo, hi) = match (picked.first(), picked.last()) {
            (Some(first), Some(before)) => {
                let within = self.compare(CoreBinOp::Le, self.int(at)?, size.clone(), id)?;
                let next = self.arith(CoreBinOp::Add, before.clone(), self.int(1)?, id)?;
                (
                    self.select(within.clone(), next, first.clone())?,
                    self.select(within, last, first.clone())?,
                )
            }
            _ => (self.int(1)?, last),
        };
        self.each_looped(Domain::Interval { lo, hi }, &|s, i| {
            let mut picked = picked.clone();
            picked.push(i);
            s.each_pick(members, n, size, picked, id, visit)
        })
    }

    /// Visits `listed`, members TLC enumerates in this order, repeats included, by a loop over
    /// each stretch a set holds in the same order
    pub(in crate::pipeline::specialize) fn each_listed(
        &mut self,
        listed: &[CanonValue],
        visit: Visit<'_, 'a>,
    ) -> R<Action> {
        if listed.len() <= self.unroll {
            let alts = (listed.iter())
                .map(|x| self.region(|s| visit(s, CoreVal::Static(x.clone()))))
                .collect::<R<Vec<_>>>()?;
            return Ok(choose(alts));
        }
        let mut alts = Vec::new();
        for run in listed.chunk_by(|a, b| self.tree.cmp(a, b) == Ok(std::cmp::Ordering::Less)) {
            if alts.len() == self.unroll {
                return too_large("an assignment's members", Some(listed.len()), None);
            }
            let set = self.op(self.tree.set(run.to_vec()), None)?;
            alts.push(self.region(|s| s.each_in(Domain::Set(CoreVal::Static(set)), visit))?);
        }
        Ok(choose(alts))
    }

    /// `\E` of Init over sets too large to list, each context of the bounds in TLC's order, the
    /// first varying fastest
    pub(in crate::pipeline::specialize) fn each_context(
        &mut self,
        binds: &'a [Bind],
        env: &Env<'a>,
        st: &St<'a>,
        id: Option<ExprId>,
        visit: VisitRow<'_, 'a>,
    ) -> R<Action> {
        self.binds_tuples(st, binds, env)?;
        let mut sets: Vec<SetVal<'a>> = Vec::new();
        let mut of = Vec::with_capacity(binds.len());
        for b in binds {
            if !(b.shares_set && !sets.is_empty()) {
                sets.push(self.domain_val(&b.set, env, st)?);
            }
            of.push(sets.len() - 1);
        }
        let factors: Vec<_> = of.iter().rev().map(|&i| &sets[i]).collect();
        self.each_row(&factors, Vec::new(), id, &|s, mut row| {
            row.reverse();
            visit(s, row)
        })
    }

    /// The set a bound of Init ranges over, whole where it can be listed
    fn domain_val(&mut self, set: &'a Expr, env: &Env<'a>, st: &St<'a>) -> R<SetVal<'a>> {
        self.listed_or_walked(
            st,
            set,
            env,
            |s| {
                let set = s.value(set, env, st)?;
                s.enumerable(set, None).map(SetVal::Value)
            },
            |set| set,
        )
    }

    /// What `list` gives, or `walk` of the set `e` where listing it declines and a walk of Init
    /// can visit its members one by one instead
    pub(super) fn listed_or_walked<T>(
        &mut self,
        st: &St<'a>,
        e: &'a Expr,
        env: &Env<'a>,
        list: impl FnOnce(&mut Self) -> R<T>,
        walk: impl FnOnce(SetVal<'a>) -> T,
    ) -> R<T> {
        if !self.runs_init(st) {
            return list(self);
        }
        // a value may hold a powerset of more members than a walk lists
        if matches!(self.form(st, e, env), SetClass::Lazy(LazyForm::Subset))
            && let Ok(set) = self.attempt(|s| s.set_val(e, env, st))
            && set.is_large_powerset()
        {
            return Ok(walk(set));
        }
        match self.attempt(list) {
            Err(Halt::Decline(whole)) => match self.attempt(|s| s.set_val(e, env, st)) {
                Ok(set) if set.walks_apart() => Ok(walk(set)),
                Ok(_) => Err(Halt::Decline(whole)),
                Err(Halt::Decline(_)) => Err(Halt::Decline(whole)),
                Err(h @ (Halt::Fails(_) | Halt::Halted(_))) => Err(h),
            },
            listed => listed,
        }
    }
}
