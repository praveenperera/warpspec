//! `\A` in an action over members known only at run time. TLC lists every context, walks the
//! first and conses the others onto the conjuncts left, so they run last to second, with the
//! assignments the first made

use std::rc::Rc;

use warpspec_sema::hir::{Bind, Expr, ExprId};

use super::action::{A, Cont, one_path};
use super::env::Env;
use super::{R, Spec, St, static_bool, unsupported};
use crate::pipeline::core_ir::{
    Action, CoreBinOp, CoreVal, Domain, FoldSource, IterPlan, LoopPlan, MANY, Order, Seek, Sort,
    Stmt, action_needs_runtime, action_raises,
};
use crate::pipeline::types::TrapReason;

/// What a trial walk of the body tells about every member
struct Tested {
    /// At most one path for each member, which makes the body a test
    single: bool,
    /// A member can raise an error or have an effect, so the order of the members shows
    shows: bool,
}

impl<'a> Spec<'a> {
    /// A universal action over domains known only at run time
    pub(super) fn forall_loop(
        &mut self,
        (binds, domains): (&'a [Bind], Vec<Domain>),
        body: &'a Expr,
        env: &Env<'a>,
        k: Rc<Cont<'a>>,
        st: St<'a>,
        id: Option<ExprId>,
    ) -> A {
        if !st.mode.action() {
            return unsupported("a universal action over a set known only at run time in Init");
        }
        let outer = std::mem::take(&mut self.new_assignment);
        let tested = self.each_tested((binds, &domains), body, env, &st, id);
        let assigns = std::mem::replace(&mut self.new_assignment, outer);
        if assigns {
            return self.forall_first((binds, domains), body, env, k, st, id);
        }
        let tested = tested?;
        let order = match tested.shows && tested.single && self.in_order(binds, &domains, env, &st)
        {
            true => Order::Consed,
            false => Order::Listed,
        };
        self.forall_members((binds, domains), (order, tested), body, env, k, st, id)
    }

    /// The members after the first, whose assignments `st` holds
    pub(super) fn forall_tail(
        &mut self,
        (binds, domains): (&'a [Bind], Vec<Domain>),
        body: &'a Expr,
        env: &Env<'a>,
        k: Rc<Cont<'a>>,
        st: St<'a>,
        id: Option<ExprId>,
    ) -> A {
        let tested = self.each_tested((binds, &domains), body, env, &st, id)?;
        let walk = (Order::Tail, tested);
        self.forall_members((binds, domains), walk, body, env, k, st, id)
    }

    /// Whether the members of every domain come in TLC's order
    fn in_order(&self, binds: &'a [Bind], domains: &[Domain], env: &Env<'a>, st: &St<'a>) -> bool {
        (binds.iter().zip(domains)).all(|(b, domain)| match domain {
            Domain::Interval { .. } => true,
            Domain::Set(_) => self.form(st, &b.set, env).reduces() == Some(true),
        })
    }

    /// The body for one member, which ends where it has assigned no variable itself
    fn passes(
        &mut self,
        (binds, members): (&'a [Bind], Vec<CoreVal>),
        body: &'a Expr,
        env: &Env<'a>,
        st: &St<'a>,
        id: Option<ExprId>,
    ) -> A {
        let assigned = st.primed.iter().flatten().count();
        self.region(|s| {
            let benv = s.bind_members(binds, members, env, id)?;
            s.act(body, &benv, Rc::new(Cont::Passed(assigned)), st.clone())
        })
    }

    fn each_tested(
        &mut self,
        (binds, domains): (&'a [Bind], &[Domain]),
        body: &'a Expr,
        env: &Env<'a>,
        st: &St<'a>,
        id: Option<ExprId>,
    ) -> R<Tested> {
        self.trial(|s| {
            let (_, members) = s.plan(domains.to_vec());
            let search = s.looped(|s| s.passes((binds, members), body, env, st, id))?;
            Ok(Tested {
                single: one_path(&search),
                shows: action_raises(&search) || action_needs_runtime(&search),
            })
        })
    }

    /// Whether every member could be walked first with no error. Each then relates the two
    /// states alone, by as many paths whether it assigns the variables or tests them, so the
    /// successors are those of any order
    fn first_by_any(
        &mut self,
        (binds, domains): (&'a [Bind], &[Domain]),
        body: &'a Expr,
        env: &Env<'a>,
        st: &St<'a>,
        id: Option<ExprId>,
    ) -> R<bool> {
        self.trial(|s| {
            let (_, members) = s.plan(domains.to_vec());
            let search = s.looped(|s| {
                s.region(|s| {
                    let benv = s.bind_members(binds, members, env, id)?;
                    s.act(body, &benv, Rc::new(Cont::Found), st.clone())
                })
            })?;
            Ok(!action_raises(&search) && !action_needs_runtime(&search))
        })
    }

    /// Walks the first member as an action, so each path carries its assignments into the
    /// members left and then into the conjuncts of `k`
    fn forall_first(
        &mut self,
        (binds, domains): (&'a [Bind], Vec<Domain>),
        body: &'a Expr,
        env: &Env<'a>,
        k: Rc<Cont<'a>>,
        st: St<'a>,
        id: Option<ExprId>,
    ) -> A {
        if !self.in_order(binds, &domains, env, &st)
            && !self.first_by_any((binds, &domains), body, env, &st, id)?
        {
            return unsupported("an assignment by the first member of a set TLC keeps unlisted");
        }
        let mut some = self.bool(true);
        for domain in &domains {
            let here = match domain {
                Domain::Interval { lo, hi } => {
                    self.compare(CoreBinOp::Le, lo.clone(), hi.clone(), id)?
                }
                Domain::Set(set) => {
                    let none = self.is_empty_set(set, id)?;
                    self.not(none)
                }
            };
            some = self.connect(true, some, here);
        }
        let first = |s: &mut Self, k: Rc<Cont<'a>>, st: St<'a>| {
            let members = (domains.iter())
                .map(|domain| match domain {
                    Domain::Interval { lo, .. } => Ok(lo.clone()),
                    Domain::Set(set) => s.first_member(set.clone(), id),
                })
                .collect::<R<Vec<_>>>()?;
            let benv = s.bind_members(binds, members, env, id)?;
            let tail = Rc::new(Cont::ForallTail {
                binds,
                body,
                env: env.clone(),
                domains: domains.clone(),
                site: id,
                next: k,
            });
            s.act(body, &benv, tail, st)
        };
        match static_bool(&some) {
            Some(true) => first(self, k, st),
            Some(false) => self.next_conj(k, st),
            None => {
                let then = self.branch(|s| first(s, k.clone(), st.clone()))?;
                let els = self.branch(|s| s.next_conj(k, st))?;
                Ok(Action::If {
                    cond: some,
                    then: Box::new(then),
                    els: Box::new(els),
                })
            }
        }
    }

    /// Goes on with `k` as often as the members hold together. Where the order of the walk is
    /// not TLC's, an error stops the run, and every member is tested so none stays hidden
    /// behind one that fails
    fn forall_members(
        &mut self,
        (binds, domains): (&'a [Bind], Vec<Domain>),
        (order, tested): (Order, Tested),
        body: &'a Expr,
        env: &Env<'a>,
        k: Rc<Cont<'a>>,
        st: St<'a>,
        id: Option<ExprId>,
    ) -> A {
        let exact = tested.single && order != Order::Listed;
        let stops = exact || !tested.shows;
        let ways = self.order_free(exact, id, |s| {
            let (plan, members) = s.plan(domains);
            if tested.single && stops {
                let acc = s.b.fresh_temp(Sort::Bool);
                let body = s.looped(|s| {
                    s.block(|s| {
                        let search = s.passes((binds, members), body, env, &st, id)?;
                        Ok(s.witness(Seek::Any, search))
                    })
                })?;
                s.b.push(Stmt::universal(acc, order, plan, body));
                return Ok(CoreVal::Dynamic(acc, Sort::Bool));
            }
            let source = match order {
                Order::Listed | Order::Consed => FoldSource::Members(plan),
                Order::Tail => FoldSource::Tail(plan),
            };
            if tested.single {
                let all = s.bool(true);
                return s.fold_loop(all, source, id, |s, acc| {
                    let search = s.passes((binds, members.clone()), body, env, &st, id)?;
                    let holds = s.witness(Seek::Any, search);
                    Ok(s.connect(true, acc, holds))
                });
            }
            let one = CoreVal::Static(s.tree.int(1));
            s.fold_loop(one, source, id, |s, acc| {
                let zero = CoreVal::Static(s.tree.int(0));
                let none = match stops {
                    true => s.eq(acc.clone(), zero.clone(), id)?,
                    false => s.bool(false),
                };
                s.cond(
                    none,
                    |_| Ok(zero),
                    |s| {
                        let search = s.passes((binds, members.clone()), body, env, &st, id)?;
                        let ways = s.witness(Seek::Count, search);
                        let few = CoreVal::Static(s.tree.int(MANY - 1));
                        for n in [&ways, &acc] {
                            let fits = s.compare(CoreBinOp::Le, n.clone(), few.clone(), id)?;
                            let what = "the ways a universal action holds";
                            s.trap_unless(fits, TrapReason::Capacity, what, id)?;
                        }
                        s.arith(CoreBinOp::Mul, acc, ways, id)
                    },
                )
            })
        })?;
        if tested.single {
            return self.guarded(ways, k, st);
        }
        let lo = CoreVal::Static(self.tree.int(1));
        let (bound, _) = self.bound(Domain::Interval { lo, hi: ways });
        let body = self.looped(|s| s.region(|s| s.next_conj(k, st)))?;
        Ok(Action::ForEach {
            plan: LoopPlan::Enumerate(IterPlan {
                bounds: vec![bound],
            }),
            body: Box::new(body),
        })
    }
}
