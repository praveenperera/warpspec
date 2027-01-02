//! The domains a binder ranges over and the locals each of its members opens

use warpspec_abi::FaultCause;
use warpspec_sema::hir::{Bind, BuiltinId, ExprId, ExprKind};
use warpspec_value::canon::{CanonValue, ops};

use super::super::env::{Env, Scoped, Source};
use super::super::value::Demand;
use super::super::{Halt, MAX_UNROLL, R, Spec, St, sorts, static_int};
use crate::pipeline::analysis::{SetClass, lists_tuples};
use crate::pipeline::core_ir::{Bound as PlanBound, CoreVal, Domain, IterPlan, Sort};
use crate::pipeline::types::DeclineReason;

/// How many parts a member bound by a tuple of names may have where TLC takes it apart
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::pipeline::specialize) enum TupleWidth {
    /// One for each name: quantifiers, set maps, CHOOSE and an unlisted filter
    Exact,
    /// At least one for each name, the rest unread: filtering a listed set and building a
    /// function's graph
    AtLeast,
    /// TLC takes it apart either way, so one with more parts stops the run
    Unsettled,
}

impl TupleWidth {
    /// The width a filter over a set TLC may list asks for
    pub(super) fn of_filter(base: SetClass) -> Self {
        match base.reduces() {
            Some(true) => Self::AtLeast,
            Some(false) => Self::Exact,
            None => Self::Unsettled,
        }
    }

    /// The width a constructor asks for, whose unbuilt function takes a key apart exactly
    pub(in crate::pipeline::specialize) fn of_constructor(builds: bool) -> Self {
        if builds {
            Self::AtLeast
        } else {
            Self::Unsettled
        }
    }
}

impl<'a> Spec<'a> {
    /// Each bound's domain, evaluated once in source order, each checked enumerable before
    /// the next is evaluated
    pub(in crate::pipeline::specialize) fn bind_sets(
        &mut self,
        binds: &'a [Bind],
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<Vec<CoreVal>> {
        self.binds_tuples(st, binds, env)?;
        let mut sets: Vec<CoreVal> = Vec::with_capacity(binds.len());
        for b in binds {
            let s = match self.shared_set(b, &sets) {
                Some(prev) => prev,
                None => {
                    let v = self.bound_value(b, env, st, Demand::Listed)?;
                    self.enumerable(v, id)?
                }
            };
            sets.push(s);
        }
        Ok(sets)
    }

    /// The domains of a function constructor. TLC evaluates them all, and asks for their
    /// members only once something reads the function. Where `listed` does not say that is
    /// next, a domain that is no set stops the run instead
    pub(in crate::pipeline::specialize) fn constructor_sets(
        &mut self,
        binds: &'a [Bind],
        env: &Env<'a>,
        st: &St,
        listed: bool,
        id: Option<ExprId>,
    ) -> R<Vec<CoreVal>> {
        let demand = match listed {
            true => Demand::Listed,
            false => Demand::Value,
        };
        let sets = self.evaluated_sets(binds, env, st, demand)?;
        let raising = match listed {
            true => self.raising,
            false => self.raising.entry(),
        };
        self.raising(raising, |s| s.all_enumerable(sets, id))
    }

    /// Each bound's domain, evaluated once in source order
    pub(in crate::pipeline::specialize) fn evaluated_sets(
        &mut self,
        binds: &'a [Bind],
        env: &Env<'a>,
        st: &St,
        demand: Demand,
    ) -> R<Vec<CoreVal>> {
        self.binds_tuples(st, binds, env)?;
        let mut sets: Vec<CoreVal> = Vec::with_capacity(binds.len());
        for b in binds {
            let s = match self.shared_set(b, &sets) {
                Some(prev) => prev,
                None => self.bound_value(b, env, st, demand)?,
            };
            sets.push(s);
        }
        Ok(sets)
    }

    pub(in crate::pipeline::specialize) fn all_enumerable(
        &mut self,
        sets: Vec<CoreVal>,
        id: Option<ExprId>,
    ) -> R<Vec<CoreVal>> {
        sets.into_iter().map(|v| self.enumerable(v, id)).collect()
    }

    /// The domain `b` shares with the bound before it, whose domain is the last of `sets`
    fn shared_set(&self, b: &Bind, sets: &[CoreVal]) -> Option<CoreVal> {
        sets.last().filter(|_| b.shares_set).cloned()
    }

    fn bound_value(&mut self, b: &'a Bind, env: &Env<'a>, st: &St, demand: Demand) -> R<CoreVal> {
        match self.kept_domains.get(&b.set.id()) {
            Some(kept) => Ok(CoreVal::Static(kept.clone())),
            None => self.value_by(&b.set, env, st, demand),
        }
    }

    /// A decline of a tuple of names bound to a member TLC may hold as a function on `1..n`,
    /// which it refuses to take apart. Only CHOOSE and a function's application convert it
    pub(super) fn binds_tuples(&self, st: &St, binds: &'a [Bind], env: &Env<'a>) -> R<()> {
        let mut bounds = binds.iter().filter(|b| b.tuple);
        let refused = bounds.find(|b| !lists_tuples(self.input, self.form_scope(st), &b.set, env));
        match refused {
            Some(b) => Err(Halt::from(DeclineReason::IdentitySensitive {
                op: None,
                expr: Some(b.set.id()),
                why: "a tuple of names bound to what TLC may hold as a function".into(),
            })),
            None => Ok(()),
        }
    }

    /// The domains a quantifier's bounds range over, evaluated as [`Self::bind_sets`] does.
    /// An interval written as `lo..hi` whose bounds are known only at run time, or which is
    /// too long to unroll, is walked without ever being a set, as TLC walks it
    pub(in crate::pipeline::specialize) fn bind_domains(
        &mut self,
        binds: &'a [Bind],
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<Vec<Domain>> {
        self.binds_tuples(st, binds, env)?;
        let mut domains: Vec<Domain> = Vec::with_capacity(binds.len());
        for b in binds {
            let domain = match (domains.last(), &b.set.kind) {
                (Some(prev), _) if b.shares_set => prev.clone(),
                (_, ExprKind::Builtin(BuiltinId::Range, args)) if args.len() == 2 => {
                    self.charge(1)?;
                    let at = Some(b.set.id());
                    let lo = self.value(&args[0], env, st)?;
                    let hi = self.value(&args[1], env, st)?;
                    self.walked_interval(lo, hi, at)?
                }
                _ => {
                    let v = self.value_by(&b.set, env, st, Demand::Listed)?;
                    Domain::Set(self.enumerable(v, id)?)
                }
            };
            domains.push(domain);
        }
        Ok(domains)
    }

    /// `lo..hi`, a set where both bounds are known and few enough members lie between them
    fn walked_interval(&mut self, lo: CoreVal, hi: CoreVal, id: Option<ExprId>) -> R<Domain> {
        let lo = self.integer(lo, FaultCause::EvalError, id)?;
        let hi = self.integer(hi, FaultCause::EvalError, id)?;
        let (Some(l), Some(h)) = (static_int(&lo), static_int(&hi)) else {
            return Ok(Domain::Interval { lo, hi });
        };
        // an empty interval has no members
        let len = (i64::from(h) - i64::from(l) + 1).max(0);
        if usize::try_from(len).map_or(true, |n| n > MAX_UNROLL) {
            return Ok(Domain::Interval { lo, hi });
        }
        let xs = (l..=h).map(|i| self.tree.int(i)).collect();
        self.op(self.tree.set(xs), id)
            .map(|set| Domain::Set(CoreVal::Static(set)))
    }

    /// The contexts of bounds over the static `sets`, in TLC's `ContextEnumerator` order (the
    /// first bound varies fastest), each the member of each set
    pub(in crate::pipeline::specialize) fn contexts(
        &mut self,
        sets: &[CanonValue],
    ) -> R<Vec<Vec<CanonValue>>> {
        let dims = sets
            .iter()
            .map(|s| self.set_members(s, None))
            .collect::<R<_>>()?;
        let rows = ops::product_rows(dims, MAX_UNROLL, "the contexts of a bound");
        Ok(self.op(rows, None)?.collect())
    }

    /// `env` with the frames one context of `binds` pushes, each tuple bound destructured now,
    /// TLC's error for a member of another length
    pub(in crate::pipeline::specialize) fn bind_context(
        &mut self,
        binds: &'a [Bind],
        ctx: &[CanonValue],
        env: &Env<'a>,
        id: Option<ExprId>,
    ) -> R<Env<'a>> {
        self.bind_walked(binds, ctx, TupleWidth::Exact, env, id)
    }

    /// [`Self::bind_context`] where TLC asks a tuple bound's member for `width`
    pub(in crate::pipeline::specialize) fn bind_walked(
        &mut self,
        binds: &'a [Bind],
        ctx: &[CanonValue],
        width: TupleWidth,
        env: &Env<'a>,
        id: Option<ExprId>,
    ) -> R<Env<'a>> {
        let mut inner = env.clone();
        for (b, x) in binds.iter().zip(ctx) {
            let slots = self.bind_member(b, CoreVal::Static(x.clone()), width, id)?;
            inner = self.push_env_from(
                &inner,
                slots,
                Source::MemberOf(Scoped {
                    expr: &b.set,
                    env: env.clone(),
                }),
            );
        }
        Ok(inner)
    }

    /// One bound of a loop over `domain` and the member its body reads
    pub(in crate::pipeline::specialize) fn bound(
        &mut self,
        domain: Domain,
    ) -> (PlanBound, CoreVal) {
        let sort = match &domain {
            Domain::Set(set) => sorts::elem(&sorts::of(set)),
            Domain::Interval { .. } => Sort::Int,
        };
        let shape = self.member_shape(&domain);
        let elem = self.temp(sort.clone(), shape);
        let x = CoreVal::Dynamic(elem, sort.clone());
        (PlanBound { elem, sort, domain }, x)
    }

    /// The plan of a loop over `domains` and the members its body reads
    pub(in crate::pipeline::specialize) fn plan(
        &mut self,
        domains: Vec<Domain>,
    ) -> (IterPlan, Vec<CoreVal>) {
        let (bounds, members) = domains.into_iter().map(|d| self.bound(d)).unzip();
        (IterPlan { bounds }, members)
    }

    /// The environment of a loop's body, each tuple bound taken apart now
    pub(in crate::pipeline::specialize) fn bind_members(
        &mut self,
        binds: &'a [Bind],
        members: Vec<CoreVal>,
        env: &Env<'a>,
        id: Option<ExprId>,
    ) -> R<Env<'a>> {
        self.bind_loop(binds, members, TupleWidth::Exact, env, id)
    }

    /// [`Self::bind_members`] where TLC asks a tuple bound's member for `width`
    pub(in crate::pipeline::specialize) fn bind_loop(
        &mut self,
        binds: &'a [Bind],
        members: Vec<CoreVal>,
        width: TupleWidth,
        env: &Env<'a>,
        id: Option<ExprId>,
    ) -> R<Env<'a>> {
        let mut inner = env.clone();
        for (b, x) in binds.iter().zip(members) {
            let slots = self.bind_member(b, x, width, id)?;
            inner = self.push_env_from(
                &inner,
                slots,
                Source::MemberOf(Scoped {
                    expr: &b.set,
                    env: env.clone(),
                }),
            );
        }
        Ok(inner)
    }
}
