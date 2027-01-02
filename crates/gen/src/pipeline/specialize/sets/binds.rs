//! The domains a binder ranges over and the locals each of its members opens

use std::rc::Rc;

use warpspec_abi::FaultCause;
use warpspec_sema::hir::{Bind, BuiltinId, Expr, ExprId, ExprKind, Name};
use warpspec_value::canon::{CanonValue, ops};

use super::super::env::{Env, Scoped, Source};
use super::super::undo::Trial;
use super::super::value::{Demand, Factored};
use super::super::{Halt, MAX_UNROLL, R, Spec, St, sorts, static_int};
use super::each::walked;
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

/// What one bound of a quantifier ranges over
#[derive(Clone)]
pub(in crate::pipeline::specialize) enum BoundWalk {
    Each(Domain),
    /// Every choice of one member from each part, joined to one value: a product or a record
    /// set. TLC lists it first, so its members count against `-maxSetSize`, but they come in
    /// this order and the walk holds one at a time
    Joined(Vec<Domain>, Join),
}

/// How the parts of a member of a product, a record set or a set of functions make that member
#[derive(Clone)]
pub(in crate::pipeline::specialize) enum Join {
    Tuple,
    /// The names of the fields, one for each part
    Record(Rc<[Name]>),
    /// The keys of the function, one for each part
    Function(Rc<[CanonValue]>),
}

/// The member one bound has in a loop's body
#[derive(Clone)]
pub(in crate::pipeline::specialize) enum BoundMember {
    Whole(CoreVal),
    Parts(Vec<CoreVal>, Join),
}

impl BoundWalk {
    /// What the walk ranges over, one domain for each part of a member
    pub(in crate::pipeline::specialize) fn domains(&self) -> &[Domain] {
        match self {
            Self::Each(domain) => std::slice::from_ref(domain),
            Self::Joined(parts, _) => parts,
        }
    }
}

impl BoundMember {
    /// The values that tell one member of a bound from another
    pub(in crate::pipeline::specialize) fn parts(&self) -> &[CoreVal] {
        match self {
            Self::Whole(x) => std::slice::from_ref(x),
            Self::Parts(parts, _) => parts,
        }
    }
}

impl<'a> Spec<'a> {
    /// Each bound's domain, evaluated once in source order, each checked enumerable before
    /// the next is evaluated. TLC lists them at once where demand `d` says so
    pub(in crate::pipeline::specialize) fn bind_sets(
        &mut self,
        binds: &'a [Bind],
        env: &Env<'a>,
        st: &St,
        d: Demand,
        id: Option<ExprId>,
    ) -> R<Vec<CoreVal>> {
        self.bound_sets(binds, env, st, id, |s, set| {
            s.domain_set(set, env, st, d, id)
        })
    }

    /// [`Self::bind_sets`] for a quantifier of Init. TLC lists every domain before it binds a
    /// member, so a lazy set's test that fails ends the walk before any state
    pub(in crate::pipeline::specialize) fn listed_domains(
        &mut self,
        binds: &'a [Bind],
        env: &Env<'a>,
        st: &St<'a>,
        id: Option<ExprId>,
    ) -> R<Vec<CoreVal>> {
        self.bound_sets(binds, env, st, id, |s, set| {
            let whole = match s.attempt(|s| s.domain_set(set, env, st, Demand::Listed, id)) {
                Err(Halt::Decline(whole)) => whole,
                r => return r,
            };
            let listed = s.attempt(|s| {
                let stream = s.stream(set, env, st)?;
                s.exhaust(&stream, None, st, set.id())
            });
            match listed {
                Ok(()) | Err(Halt::Decline(_)) => Err(Halt::Decline(whole)),
                Err(h @ (Halt::Fails(_) | Halt::Halted(_))) => Err(h),
            }
        })
    }

    /// [`Self::listed_domains`] as what a walk of Init visits
    pub(in crate::pipeline::specialize) fn listed_walks(
        &mut self,
        binds: &'a [Bind],
        env: &Env<'a>,
        st: &St<'a>,
        id: Option<ExprId>,
    ) -> R<Vec<BoundWalk>> {
        let sets = self.listed_domains(binds, env, st, id)?;
        let walks = sets.into_iter().map(|s| BoundWalk::Each(Domain::Set(s)));
        Ok(walks.collect())
    }

    fn bound_sets(
        &mut self,
        binds: &'a [Bind],
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
        mut value: impl FnMut(&mut Self, &'a Expr) -> R<CoreVal>,
    ) -> R<Vec<CoreVal>> {
        self.binds_tuples(st, binds, env)?;
        let mut sets: Vec<CoreVal> = Vec::with_capacity(binds.len());
        for b in binds {
            let s = match sets.last() {
                Some(prev) if b.shares_set => prev.clone(),
                Some(_) | None => match self.kept_domains.get(&b.set.id()) {
                    Some(kept) => {
                        let kept = CoreVal::Static(kept.clone());
                        self.enumerable(kept, id)?
                    }
                    None => value(self, &b.set)?,
                },
            };
            sets.push(s);
        }
        Ok(sets)
    }

    /// The value of the domain `set`, TLC's error for one it cannot list. Where demand `d` does
    /// not say that TLC lists it, one that is no set stops the run
    pub(in crate::pipeline::specialize) fn domain_set(
        &mut self,
        set: &'a Expr,
        env: &Env<'a>,
        st: &St,
        d: Demand,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let class = self.value_class(st, set, env);
        let v = self.value_by(set, env, st, d.of_operand())?;
        if !d.tests_empty() || class.class.reduces() == Some(true) {
            let is_set = match class.class.reduces() == Some(true) {
                true => self.reduces(&v, class.basis, id)?,
                false => self.is_set(&v, id)?,
            };
            self.kept_at_once(is_set, d, id)?;
        }
        self.enumerable(v, id)
    }

    /// A decline of a tuple of names bound to a member TLC may hold as a function on `1..n`,
    /// which it refuses to take apart. Only CHOOSE and a function's application convert it
    pub(in crate::pipeline::specialize) fn binds_tuples(
        &self,
        st: &St,
        binds: &'a [Bind],
        env: &Env<'a>,
    ) -> R<()> {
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

    /// What a quantifier's bounds range over, evaluated as [`Self::bind_sets`] does. An
    /// interval `lo..hi` whose bounds are known only at run time, or which is too long to
    /// unroll, is walked without ever being a set, as TLC walks it. A product or a record set
    /// with a part known only at run time is counted as TLC lists it, and walked part by part
    pub(in crate::pipeline::specialize) fn bind_domains(
        &mut self,
        binds: &'a [Bind],
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<Vec<BoundWalk>> {
        self.walked_domains(binds, env, st, false, id)
    }

    /// [`Self::bind_domains`] of a quantifier that tests its members, which also walks an
    /// interval too long to unroll that a name stands for
    pub(in crate::pipeline::specialize) fn quantified_domains(
        &mut self,
        binds: &'a [Bind],
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<Vec<BoundWalk>> {
        self.walked_domains(binds, env, st, true, id)
    }

    fn walked_domains(
        &mut self,
        binds: &'a [Bind],
        env: &Env<'a>,
        st: &St,
        named: bool,
        id: Option<ExprId>,
    ) -> R<Vec<BoundWalk>> {
        self.binds_tuples(st, binds, env)?;
        let mut domains: Vec<BoundWalk> = Vec::with_capacity(binds.len());
        for b in binds {
            let domain = match (domains.last(), &b.set.kind) {
                (Some(prev), _) if b.shares_set => prev.clone(),
                (_, ExprKind::Builtin(BuiltinId::Range, args)) if args.len() == 2 => {
                    self.charge(1)?;
                    let at = Some(b.set.id());
                    let lo = self.value(&args[0], env, st)?;
                    let hi = self.value(&args[1], env, st)?;
                    BoundWalk::Each(self.walked_interval(lo, hi, at)?)
                }
                _ => match self.walked_product(&b.set, env, st)? {
                    Some(Factored::Parts(parts, join)) => {
                        self.charge_parts(&parts, Some(b.set.id()))?;
                        let parts = parts.into_iter().map(|v| Domain::Set(v.into_set()));
                        BoundWalk::Joined(parts.collect(), join)
                    }
                    Some(Factored::Listed(set)) => BoundWalk::Each(Domain::Set(set)),
                    // TLC sorts a domain before it takes its first member
                    Some(Factored::Unsorted { .. }) | None => {
                        if named && let Some(domain) = self.wide_domain(&b.set, env, st)? {
                            domains.push(BoundWalk::Each(domain));
                            continue;
                        }
                        let set = self.domain_set(&b.set, env, st, Demand::Sorted, id)?;
                        BoundWalk::Each(Domain::Set(set))
                    }
                },
            };
            domains.push(domain);
        }
        Ok(domains)
    }

    /// The product or record set `e` is, under the definitions around it, with its parts
    /// evaluated. None for any other set, and where a part fails or has no one value, which
    /// [`Self::domain_set`] settles
    fn walked_product(&mut self, e: &'a Expr, env: &Env<'a>, st: &St) -> R<Option<Factored>> {
        let Some((e, env)) = self.unwrap_set_tracked(st, e, env) else {
            return Ok(None);
        };
        let id = Some(e.id());
        let demand = Demand::Sorted.of_operand();
        let factors = self.probe(|s| {
            let factors = if let ExprKind::Product(xs) = &e.kind {
                s.product_factors(xs, id, &env, st, demand)?
            } else if let ExprKind::RecordSet(fs) = &e.kind {
                s.record_factors(fs, id, &env, st, demand)?
            } else {
                return Ok(Trial::Proof(None));
            };
            Ok(match factors {
                Factored::Listed(_) | Factored::Parts(..) => Trial::Kept(Some(factors)),
                Factored::Unsorted { .. } => Trial::Proof(None),
            })
        });
        match factors {
            Err(Halt::Fails(_) | Halt::Decline(_)) => Ok(None),
            factors => factors,
        }
    }

    /// `lo..hi`, a set where both bounds are known and few enough members lie between them
    pub(super) fn walked_interval(
        &mut self,
        lo: CoreVal,
        hi: CoreVal,
        id: Option<ExprId>,
    ) -> R<Domain> {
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
        let rows = ops::product_rows(dims, self.max_listed(), "the contexts of a bound");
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
        let domain = walked(self.tree, domain);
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

    /// [`Self::plan`] for what a quantifier's bounds range over
    pub(in crate::pipeline::specialize) fn walk_plan(
        &mut self,
        walks: Vec<BoundWalk>,
    ) -> (IterPlan, Vec<BoundMember>) {
        let mut bounds = Vec::with_capacity(walks.len());
        let mut members = Vec::with_capacity(walks.len());
        for walk in walks {
            members.push(match walk {
                BoundWalk::Each(domain) => {
                    let (bound, x) = self.bound(domain);
                    bounds.push(bound);
                    BoundMember::Whole(x)
                }
                BoundWalk::Joined(parts, join) => {
                    let (inner, parts) = self.plan(parts);
                    // the last part of a product varies fastest, the first bound of a plan does
                    bounds.extend(inner.bounds.into_iter().rev());
                    BoundMember::Parts(parts, join)
                }
            });
        }
        (IterPlan { bounds }, members)
    }

    /// A member of a product or a record set from its parts
    pub(in crate::pipeline::specialize) fn join(
        &mut self,
        parts: Vec<CoreVal>,
        join: &Join,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        match join {
            Join::Tuple => self.make_seq(parts, id),
            Join::Record(names) => {
                let fields = names.iter().copied().zip(parts).collect();
                self.make_record(fields, id)
            }
            Join::Function(keys) => {
                self.make_function(keys.iter().cloned().zip(parts).collect(), id)
            }
        }
    }

    /// The environment of a loop's body, each tuple bound taken apart now
    pub(in crate::pipeline::specialize) fn bind_members(
        &mut self,
        binds: &'a [Bind],
        members: Vec<BoundMember>,
        env: &Env<'a>,
        id: Option<ExprId>,
    ) -> R<Env<'a>> {
        let members = (members.into_iter())
            .map(|x| match x {
                BoundMember::Whole(x) => Ok(x),
                BoundMember::Parts(parts, join) => self.join(parts, &join, id),
            })
            .collect::<R<_>>()?;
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
