//! Actions, walked in continuation-passing style into [`Action`] regions: the conjuncts still
//! to evaluate after a branch point are specialized inside every branch, so each path knows
//! statically which primed variables it has assigned and with what, and ends where its region
//! does
//!
//! The walk follows TLC's `getInitStates` and `getNextStates`: conjuncts left to right,
//! disjuncts as the alternatives of an [`Action::Choose`] in order, an existential as one
//! alternative per context in `ContextEnumerator` order (the first bound varying fastest) or an
//! [`Action::ForEach`] over sets known only at run time, and a universal as its first context
//! and then the others in reverse, as TLC conses them onto the conjuncts still to evaluate. A
//! path that reaches the end generates its successor ([`Generated`]): incomplete when it left
//! a variable unassigned, else judged by each CONSTRAINT and then ACTION_CONSTRAINT in order,
//! the first false one pruning it
//!
//! [`application`] says which conjuncts test a Boolean and which still branch after the last
//! assignment, including TLC's warning setting

#![deny(clippy::wildcard_enum_match_arm)]

use std::rc::Rc;

use crate::pipeline::analysis::{Application, OperatorCall, Target, application, target};
use warpspec_abi::{FaultCause, FaultStage};
use warpspec_sema::evaluation::{AfterAssigned, Entry, Walk};
use warpspec_sema::hir::{Bind, BuiltinId, Expr, ExprId, ExprKind, VarId};
use warpspec_value::canon::{CanonValue, Node, OpError, ops};

use super::env::{Bound, Callable, Env, let_frame, lookup};
use super::sets::Stream;
use super::value::static_domains;
use super::{
    DeferredFault, Fails, Halt, MAX_UNROLL, MidState, Mode, R, Spec, St, decline, judge_prefix,
    members, prefix, sorts, static_bool, too_large, unsupported,
};
use crate::pipeline::core_ir::{
    Action, Bound as PlanBound, CoreBinOp, CoreExpr, CoreVal, Def, Domain, EffectPhase, FoldSource,
    Generated, IterPlan, Judge, MANY, Seek, Slot, Sort, Stmt, action_needs_runtime, action_raises,
    each_action_stmt,
};
use crate::pipeline::types::{DeclineReason, TrapReason};

/// Members of an initial assignment from which one region for all of them is tried first
const LOOPED: usize = 256;

/// The region a walk builds, or why the path stopped
type A = R<Action>;

/// One alternative, none, or a choice between several in order
fn choose(mut alts: Vec<Action>) -> Action {
    match alts.len() {
        0 => Action::Disabled,
        1 => alts.pop().expect("one alternative"),
        _ => Action::Choose(alts),
    }
}

/// The conjuncts a path still has to evaluate, innermost first
pub(super) enum Cont<'a> {
    /// The successor is generated
    Done,
    /// The path is a witness of the ENABLED it searches
    Found,
    /// The end of the body of a universal action, which found this many variables assigned
    Passed(usize),
    Then(&'a Expr, Env<'a>, Rc<Cont<'a>>),
    /// The part of `<<A>>_v` after A: v has another value in the successor, as far as the path
    /// has assigned it, than in the current state
    Changed(&'a Expr, Env<'a>, Rc<Cont<'a>>),
    /// The parts of an `UNCHANGED` from this one on, stated by the expression
    Unchanged(Rc<[Same<'a>]>, usize, &'a Expr, Rc<Cont<'a>>),
    /// After the first action of `A \cdot B`, run `second` from its intermediate state
    Compose(Box<ComposeCont<'a>>),
    /// After the second action of `A \cdot B`, restore the outer current state and composition flag
    EndCompose {
        outer_current: Option<MidState>,
        outer_composed: bool,
        rest: Rc<Cont<'a>>,
    },
}

/// Outer state carried across the first action of `A \cdot B`
#[derive(Clone)]
pub(super) struct ComposeCont<'a> {
    second: &'a Expr,
    env: Env<'a>,
    outer_primed: Vec<Option<CoreVal>>,
    outer_deferred: Vec<Option<DeferredFault>>,
    outer_current: Option<MidState>,
    outer_composed: bool,
    rest: Rc<Cont<'a>>,
}

/// A part of `UNCHANGED x`
#[derive(Clone)]
pub(super) enum Same<'a> {
    Var(VarId),
    /// A variable an ENABLED primes apart, by its slot in the witness, whose value in the
    /// current state is its substitution's
    Apart(VarId, &'a Expr, Env<'a>),
    /// An expression TLC compares with its primed value
    Whole(&'a Expr, Env<'a>),
}

/// Whether at most one path through `a` ends in a witness
pub(super) fn one_path(a: &Action) -> bool {
    match a {
        Action::Disabled | Action::Raise(_) | Action::Found | Action::Generate(_) => true,
        Action::Do(_, rest) => one_path(rest),
        Action::If { then, els, .. } => one_path(then) && one_path(els),
        Action::Choose(_) | Action::ForEach { .. } | Action::Repeat { .. } => false,
    }
}

impl<'a> Spec<'a> {
    /// The action `e` walked from `st` in a region of its own, going on with `k`
    pub(super) fn scoped(&mut self, e: &'a Expr, env: &Env<'a>, k: Rc<Cont<'a>>, st: St) -> A {
        self.region(|s| s.act(e, env, k, st))
    }

    /// Init or one predicate in the scope frozen when startup split Next
    pub(super) fn action_root(&mut self, e: &'a Expr, env: &Env<'a>, st: St) -> A {
        self.region(|s| s.act(e, env, Rc::new(Cont::Done), st))
    }

    /// The search for a witness of `ENABLED act`, or `ENABLED <<act>>_sub`, from the current
    /// state, as `Tool.enabled` walks it: the alternatives in order, still enumerated after
    /// the last assignment
    pub(super) fn witnesses(&mut self, act: &'a Expr, sub: Option<&'a Expr>, env: &Env<'a>) -> A {
        let found = Rc::new(Cont::Found);
        let k = match sub {
            Some(v) => Rc::new(Cont::Changed(v, env.clone(), found)),
            None => found,
        };
        let st = St::new(Mode::Next, self.vars() + self.input.program.fresh.len());
        let after = std::mem::replace(&mut self.after_assigned, AfterAssigned::Walk);
        let searching = std::mem::replace(&mut self.searching, true);
        let changing = std::mem::replace(&mut self.changing, false);
        let search = self.region(|s| s.act(act, env, k, st));
        self.after_assigned = after;
        self.searching = searching;
        self.changing = changing;
        search
    }

    /// Runs `f` in a scope of its own: the statements it wrote come before the region it
    /// gives, or before the one a path that stopped ends with
    fn region(&mut self, f: impl FnOnce(&mut Self) -> A) -> A {
        let entries = self.entries;
        self.open();
        let r = f(self);
        let r = r.or_else(|h| self.closed(h).map(Fails::action));
        let stmts = self.close();
        self.entries = entries;
        r.map(|a| prefix(stmts, a))
    }

    /// [`Self::region`] for a path a run takes only where a condition known at run time holds
    fn branch(&mut self, f: impl FnOnce(&mut Self) -> A) -> A {
        self.conditional(|s| s.region(f))
    }

    fn next_conj(&mut self, k: Rc<Cont<'a>>, st: St) -> A {
        match &*k {
            Cont::Done => self.candidate(st),
            Cont::Found => Ok(Action::Found),
            Cont::Passed(n) => match st.primed.iter().flatten().count() == *n {
                true => Ok(Action::Found),
                false => {
                    unsupported("a universal action that assigns, over a set known at run time")
                }
            },
            Cont::Changed(v, env, rest) => {
                let changing = std::mem::replace(&mut self.changing, self.searching);
                let same = self.unchanged_value(v, env, &st);
                self.changing = changing;
                let changed = self.not(same?);
                self.guarded(changed, rest.clone(), st)
            }
            Cont::Then(e, env, rest) => self.act(e, env, rest.clone(), st),
            Cont::Unchanged(parts, at, e, rest) => {
                self.unchanged(parts.clone(), *at, e, rest.clone(), st)
            }
            Cont::Compose(comp) => self.finish_compose(comp, st),
            Cont::EndCompose {
                outer_current,
                outer_composed,
                rest,
            } => {
                let saved = std::mem::replace(&mut self.composed, *outer_composed);
                let next_st = St {
                    current: outer_current.clone(),
                    ..st
                };
                let res = self.next_conj(rest.clone(), next_st);
                self.composed = saved;
                res
            }
        }
    }

    /// Specializes the action `e` in `env`, then the conjuncts of `k`, on the path `st`
    fn act(&mut self, e: &'a Expr, env: &Env<'a>, k: Rc<Cont<'a>>, st: St) -> A {
        self.charge(1)?;
        let id = Some(e.id());
        let walk = match st.mode {
            Mode::Init => Walk::Init,
            Mode::Next => Walk::Next(self.after_assigned),
            Mode::State
            | Mode::View
            | Mode::Candidate
            | Mode::Step
            | Mode::Primed
            | Mode::Atom
            | Mode::Edge
            | Mode::Post => {
                return unsupported("action outside a state walk");
            }
        };
        let entry = walk.entry(&st.primed, Option::is_some);
        match application(self.input, e, entry)? {
            Application::Walk => {}
            Application::Predicate | Application::Kept(_) => {
                return self.guard_value(e, env, k, st);
            }
            Application::Function(f, args) => {
                let built = self.constructor(f, env);
                self.applied_once(f, env, built.as_ref(), &st)?;
                let Some(c) = built else {
                    return self.guard_value(e, env, k, st);
                };
                let entry = self.entry(c, args, env, &st, id)?;
                let at = st.clone();
                return self.entered(&entry, &at, |s, body, env| s.act(body, env, k, st));
            }
            Application::KeptDomain {
                op,
                owner,
                key,
                body,
            } => {
                self.kept_once(body, &st)?;
                let entry = self.kept_entry((op, owner), key, body, env, &st, id)?;
                let at = st.clone();
                return self.entered(&entry, &at, |s, body, env| s.act(body, env, k, st));
            }
            Application::Operator(OperatorCall::Global(op, args)) => {
                return self.act_call(&Callable::Global(op), args, env, k, st);
            }
            Application::Operator(OperatorCall::Local(slot, args)) => {
                return match lookup(env, slot) {
                    Some((Bound::Let(def), at)) if def.params.is_empty() && args.is_empty() => {
                        self.no_let_effects(def)?;
                        self.unfold(|s| s.act(&def.body, &at, k, st))
                    }
                    Some((Bound::Let(def), at)) => {
                        self.act_call(&Callable::Let(def, at), args, env, k, st)
                    }
                    Some((Bound::Op(c), _)) => self.act_call(&c, args, env, k, st),
                    Some((Bound::Lazy(x, xenv), _)) if args.is_empty() => self.act(x, &xenv, k, st),
                    Some((Bound::Val(_), _)) if args.is_empty() => self.guard_value(e, env, k, st),
                    Some((Bound::Lazy(..) | Bound::Val(_), _)) | None => {
                        unsupported("an unresolved local action call")
                    }
                };
            }
            Application::Value | Application::Builtin(..) => {
                return unsupported("a value without an action entry");
            }
        }
        if let Some(holds) = self.guard_test(e, env, &k, &st)? {
            return self.guarded(holds, k, st);
        }
        match &e.kind {
            ExprKind::And(xs) => {
                let k = xs
                    .iter()
                    .rev()
                    .fold(k, |k, x| Rc::new(Cont::Then(x, env.clone(), k)));
                self.next_conj(k, st)
            }
            ExprKind::Or(xs) => {
                let mut alts = Vec::with_capacity(xs.len());
                for x in xs {
                    alts.push(self.region(|s| s.act(x, env, k.clone(), st.clone()))?);
                }
                Ok(choose(alts))
            }
            ExprKind::Label(x) => self.act(x, env, k, st),
            ExprKind::Let(g, body) => {
                let env = let_frame(g, env);
                self.act(body, &env, k, st)
            }
            ExprKind::If(c, a, b) => {
                let c = self.truth(c, env, &st, "an IF condition")?;
                match static_bool(&c) {
                    Some(true) => self.act(a, env, k, st),
                    Some(false) => self.act(b, env, k, st),
                    None => {
                        let then = self.branch(|s| s.act(a, env, k.clone(), st.clone()))?;
                        let els = self.branch(|s| s.act(b, env, k, st))?;
                        Ok(Action::If {
                            cond: c,
                            then: Box::new(then),
                            els: Box::new(els),
                        })
                    }
                }
            }
            ExprKind::Case(arms, other) => self.act_case(arms, other.as_deref(), env, k, st, e),
            ExprKind::Implies(a, b) => {
                // TLC walks the consequent only where the antecedent holds, and goes on with
                // the path where it does not
                let c = self.truth(a, env, &st, "an implication")?;
                match static_bool(&c) {
                    Some(true) => self.act(b, env, k, st),
                    Some(false) => self.next_conj(k, st),
                    None => {
                        let then = self.branch(|s| s.act(b, env, k.clone(), st.clone()))?;
                        let els = self.branch(|s| s.next_conj(k, st))?;
                        Ok(Action::If {
                            cond: c,
                            then: Box::new(then),
                            els: Box::new(els),
                        })
                    }
                }
            }
            ExprKind::Quant(false, binds, body) => self.exists(binds, body, env, k, st, e),
            ExprKind::Quant(true, binds, body) => self.forall(binds, body, env, k, st, e),
            ExprKind::Call(..) | ExprKind::CallLocal(..) => {
                unsupported("operator without a call proof")
            }
            ExprKind::Local(slot) => match lookup(env, *slot) {
                Some((Bound::Lazy(x, xenv), _)) => self.act(x, &xenv, k, st),
                Some((Bound::Let(def), at)) if def.params.is_empty() => {
                    self.no_let_effects(def)?;
                    self.unfold(|s| s.act(&def.body, &at, k, st))
                }
                Some((Bound::Let(_) | Bound::Op(_) | Bound::Val(_), _)) | None => {
                    self.guard_value(e, env, k, st)
                }
            },
            ExprKind::Eq(lhs, rhs) => match self.target(lhs, env, &st)? {
                Some(v) if st.primed[v.index()].is_none() => {
                    if st.mode == Mode::Next && self.is_lazy_set_expr(rhs, env, 0) {
                        let (x, deferred) = self.eval_lazy_assign(rhs, env, &st)?;
                        let mut st = st;
                        st.deferred[v.index()] = deferred;
                        self.assign(v, x, k, st)
                    } else {
                        let x = self.value(rhs, env, &st)?;
                        self.assign(v, x, k, st)
                    }
                }
                Some(_) | None => self.guard_value(e, env, k, st),
            },
            ExprKind::In(lhs, set) => match self.target(lhs, env, &st)? {
                Some(v) if st.primed[v.index()].is_none() => {
                    if let Some((src, src_env)) = self.set_source(set, env, 32)?
                        && let ExprKind::SetFilter(b, p) = &src.kind
                        && self.narrows_lazily(src, &b.set, self.form(src, &src_env), &src_env)?
                    {
                        let base = self.stream(&b.set, &src_env, &st)?;
                        if let Stream::Static(ms) = base {
                            if !ms.is_empty() && self.facts.effects.at(p.id()).any() {
                                return unsupported(
                                    "a filter with effects TLC runs as it enumerates a lazy set",
                                );
                            }
                            if ms.len() > MAX_UNROLL {
                                return too_large(
                                    "a lazy filter assignment's members",
                                    Some(ms.len()),
                                    id,
                                );
                            }
                            let mut alts = Vec::with_capacity(ms.len());
                            for m in ms {
                                alts.push(self.region(|sp| {
                                    let benv = sp.bind_context(
                                        std::slice::from_ref(b),
                                        std::slice::from_ref(&m),
                                        &src_env,
                                        id,
                                    )?;
                                    let ok = sp.truth(p, &benv, &st, "a set filter's predicate")?;
                                    match static_bool(&ok) {
                                        Some(true) => {
                                            sp.assign(v, CoreVal::Static(m), k.clone(), st.clone())
                                        }
                                        Some(false) => Ok(Action::Disabled),
                                        None => {
                                            let then = sp.branch(|sp| {
                                                sp.assign(
                                                    v,
                                                    CoreVal::Static(m),
                                                    k.clone(),
                                                    st.clone(),
                                                )
                                            })?;
                                            Ok(Action::If {
                                                cond: ok,
                                                then: Box::new(then),
                                                els: Box::new(Action::Disabled),
                                            })
                                        }
                                    }
                                })?);
                            }
                            return Ok(choose(alts));
                        }
                    }
                    let s = self.stream(set, env, &st)?;
                    self.assign_in(v, s, k, st)
                }
                Some(_) | None => self.guard_value(e, env, k, st),
            },
            ExprKind::Builtin(warpspec_sema::hir::BuiltinId::Subseteq, args) if args.len() == 2 => {
                // `x' \subseteq S` assigns `x'` each subset of S, as `x' \in SUBSET S`
                match self.target(&args[0], env, &st)? {
                    Some(v) if st.primed[v.index()].is_none() => {
                        let s = self.subsets(&args[1], env, &st, id)?;
                        self.assign_in(v, s, k, st)
                    }
                    Some(_) | None => self.guard_value(e, env, k, st),
                }
            }
            ExprKind::App(..) => unsupported("application without a function proof"),
            ExprKind::Unchanged(x) => {
                let parts = self.unchanged_parts(x, env, &st)?;
                self.unchanged(parts, 0, e, k, st)
            }
            ExprKind::SquareAct(a, v) => {
                // `[A]_v` is `A \/ UNCHANGED v`
                let parts = self.unchanged_parts(v, env, &st)?;
                let first = self.region(|s| s.act(a, env, k.clone(), st.clone()))?;
                let second = self.region(|s| s.unchanged(parts, 0, e, k, st))?;
                Ok(Action::Choose(vec![first, second]))
            }
            ExprKind::AngleAct(a, v) => {
                self.act(a, env, Rc::new(Cont::Changed(v, env.clone(), k)), st)
            }
            ExprKind::Compose(a, b) => self.start_compose(e, a, b, env, k, st),
            ExprKind::Temporal(..) | ExprKind::Enabled(_) => {
                unsupported("a temporal or ENABLED form in an action")
            }
            ExprKind::Lit(_)
            | ExprKind::Const(_)
            | ExprKind::EvalError(_)
            | ExprKind::Unsupported(_)
            | ExprKind::Var(_)
            | ExprKind::Primed(_)
            | ExprKind::Prime(_)
            | ExprKind::Fresh(_)
            | ExprKind::Lambda(_)
            | ExprKind::OpRef(_)
            | ExprKind::Builtin(..)
            | ExprKind::Not(_)
            | ExprKind::Equiv(..)
            | ExprKind::Neq(..)
            | ExprKind::NotIn(..)
            | ExprKind::Choose(..)
            | ExprKind::SetEnum(_)
            | ExprKind::SetFilter(..)
            | ExprKind::SetMap(..)
            | ExprKind::FuncCons(..)
            | ExprKind::FuncSet(..)
            | ExprKind::Record(_)
            | ExprKind::RecordSet(_)
            | ExprKind::Except(..)
            | ExprKind::Field(..)
            | ExprKind::Tuple(_)
            | ExprKind::Product(_) => unsupported("a predicate without a value entry"),
        }
    }

    /// The variable `lhs` assigns where it stands left of `=`, `\in` or `\subseteq`: `x'` in
    /// Next, `x` in Init, through labels, aliases and the argument a parameter names
    pub(super) fn target(&self, lhs: &'a Expr, env: &Env<'a>, st: &St) -> R<Option<VarId>> {
        let init = match st.mode {
            Mode::Init => true,
            Mode::Next => false,
            Mode::State
            | Mode::View
            | Mode::Candidate
            | Mode::Step
            | Mode::Primed
            | Mode::Atom
            | Mode::Edge
            | Mode::Post => return Ok(None),
        };
        match target(self.input, lhs, init, st.primed.len(), env) {
            Target::Variable(v) => Ok(Some(v)),
            Target::Argument | Target::Nothing => Ok(None),
            Target::Deep => unsupported("an assignment through a long chain of names"),
        }
    }

    fn act_case(
        &mut self,
        arms: &'a [(Expr, Expr)],
        other: Option<&'a Expr>,
        env: &Env<'a>,
        k: Rc<Cont<'a>>,
        st: St,
        e: &'a Expr,
    ) -> A {
        let Some(((p, x), rest)) = arms.split_first() else {
            return match other {
                Some(o) => self.act(o, env, k, st),
                None => self.fail(
                    FaultCause::EvalError,
                    "Attempted to evaluate a CASE with no conditions true".into(),
                    Some(e.id()),
                ),
            };
        };
        let c = self.truth(p, env, &st, "a CASE guard")?;
        match static_bool(&c) {
            Some(true) => self.act(x, env, k, st),
            Some(false) => self.act_case(rest, other, env, k, st, e),
            None => {
                let then = self.branch(|s| s.act(x, env, k.clone(), st.clone()))?;
                let els = self.branch(|s| s.act_case(rest, other, env, k, st, e))?;
                Ok(Action::If {
                    cond: c,
                    then: Box::new(then),
                    els: Box::new(els),
                })
            }
        }
    }

    /// The rest of the path, run only where `ok` holds
    fn guarded(&mut self, ok: CoreVal, k: Rc<Cont<'a>>, st: St) -> A {
        match static_bool(&ok) {
            Some(true) => self.next_conj(k, st),
            Some(false) => Ok(Action::Disabled),
            None => {
                let then = self.branch(|s| s.next_conj(k, st))?;
                Ok(Action::If {
                    cond: ok,
                    then: Box::new(then),
                    els: Box::new(Action::Disabled),
                })
            }
        }
    }

    /// An action that is a value: its Boolean guards the rest of the path
    fn guard_value(&mut self, e: &'a Expr, env: &Env<'a>, k: Rc<Cont<'a>>, st: St) -> A {
        let v = self.truth(e, env, &st, "an action")?;
        self.guarded(v, k, st)
    }

    /// The body of `c` applied to `args` walked as an action
    fn act_call(
        &mut self,
        c: &Callable<'a>,
        args: &'a [Expr],
        env: &Env<'a>,
        k: Rc<Cont<'a>>,
        st: St,
    ) -> A {
        let at = st.clone();
        self.called(c, args, env, &at, |s, body, env| s.act(body, env, k, st))
    }

    fn assign(&mut self, v: VarId, x: CoreVal, k: Rc<Cont<'a>>, mut st: St) -> A {
        st.primed[v.index()] = Some(x);
        self.next_conj(k, st)
    }

    /// `x' \in S` for an unassigned `x'`: one alternative per member of S's stream, or a loop
    /// over a set known only at run time
    fn assign_in(&mut self, v: VarId, s: Stream, k: Rc<Cont<'a>>, st: St) -> A {
        match s {
            Stream::Concat(parts) => {
                let [first, second] = *parts;
                let a = self.region(|sp| sp.assign_in(v, first, k.clone(), st.clone()))?;
                let b = self.region(|sp| sp.assign_in(v, second, k, st))?;
                Ok(choose(vec![a, b]))
            }
            Stream::Static(ms) => {
                if st.mode == Mode::Init
                    && ms.len() > LOOPED
                    && let Some(each) = self.assign_each(v, &ms, &k, &st)?
                {
                    return Ok(each);
                }
                if ms.len() > MAX_UNROLL {
                    return too_large("an assignment's members", Some(ms.len()), None);
                }
                let mut alts = Vec::with_capacity(ms.len());
                for m in ms {
                    alts.push(
                        self.region(|sp| sp.assign(v, CoreVal::Static(m), k.clone(), st.clone()))?,
                    );
                }
                Ok(choose(alts))
            }
            Stream::Dynamic(set) => {
                let (bound, x) = self.bound(Domain::Set(set));
                let body = self.looped(|s| s.region(|s| s.assign(v, x, k, st)))?;
                Ok(Action::ForEach {
                    plan: IterPlan {
                        bounds: vec![bound],
                    },
                    body: Box::new(body),
                })
            }
        }
    }

    /// The initial states that give `v` each of `ms`, as one region the walk of Init runs per
    /// member. None where the rest of Init does more with the member than store it, which only
    /// a region written for each member can
    fn assign_each(
        &mut self,
        v: VarId,
        ms: &[CanonValue],
        k: &Rc<Cont<'a>>,
        st: &St,
    ) -> R<Option<Action>> {
        let Ok(set) = self.tree.set(ms.to_vec()) else {
            return Ok(None);
        };
        // the walk visits the set in its own order, which has to be the stream's
        if super::members(&set).as_deref() != Some(ms) {
            return Ok(None);
        }
        let set = CoreVal::Static(set);
        let mark = self.b.mark();
        let sort = sorts::elem(&sorts::of(&set));
        let elem = self.b.fresh_temp(sort.clone());
        let x = CoreVal::Dynamic(elem, sort.clone());
        let body = self.region(|s| s.assign(v, x, k.clone(), st.clone()));
        let mut plain = true;
        if let Ok(body) = &body {
            each_action_stmt(body, &mut |s| plain &= matches!(s, Stmt::Effect { .. }));
        }
        match body {
            Ok(body) if plain => Ok(Some(Action::ForEach {
                plan: IterPlan {
                    bounds: vec![PlanBound {
                        elem,
                        sort,
                        domain: Domain::Set(set),
                    }],
                },
                body: Box::new(body),
            })),
            Err(h @ Halt::Halted(_)) => Err(h),
            Ok(_) | Err(Halt::Fails(_) | Halt::Decline(_)) => {
                self.forget(mark);
                Ok(None)
            }
        }
    }

    /// `\E` in an action: each context of the bounds walks the body in TLC's order, its
    /// tuple bounds bound only as it is reached
    fn exists(
        &mut self,
        binds: &'a [Bind],
        body: &'a Expr,
        env: &Env<'a>,
        k: Rc<Cont<'a>>,
        st: St,
        e: &'a Expr,
    ) -> A {
        let id = Some(e.id());
        let domains = if st.mode == Mode::Next {
            self.bind_domains(binds, env, &st, id)?
        } else {
            // Init runs over listed members alone
            let sets = self.bind_sets(binds, env, &st, id)?;
            sets.into_iter().map(Domain::Set).collect()
        };
        if st.mode == Mode::Next
            && !self.searching
            && self.only_tests(body, env)
            && !self.facts.effects.at(body.id()).any()
            && self.should_repeat_exists(&domains)
            && let Some(repeated) =
                self.try_repeat_exists(binds, &domains, body, env, &k, &st, id)?
        {
            return Ok(repeated);
        }
        let statics = if st.mode == Mode::Next {
            self.unrolled(&domains)
        } else {
            static_domains(&domains)
        };
        match statics {
            Some(statics) => {
                let contexts = self.contexts(&statics)?;
                let mut alts = Vec::with_capacity(contexts.len());
                for ctx in contexts {
                    alts.push(self.region(|s| {
                        let benv = s.bind_context(binds, &ctx, env, id)?;
                        s.act(body, &benv, k.clone(), st.clone())
                    })?);
                }
                Ok(choose(alts))
            }
            None => {
                let (plan, members) = self.plan(domains);
                let body = self.looped(|s| {
                    s.region(|s| {
                        let benv = s.bind_members(binds, members, env, id)?;
                        s.act(body, &benv, k, st)
                    })
                })?;
                Ok(Action::ForEach {
                    plan,
                    body: Box::new(body),
                })
            }
        }
    }

    /// Whether a pure-guard existential over `domains` is wide enough to count matches into
    /// [`Action::Repeat`] instead of unrolling or running the continuation per matching element
    fn should_repeat_exists(&self, domains: &[Domain]) -> bool {
        let mut total = 1usize;
        for d in domains {
            match d {
                Domain::Interval { .. } => return true,
                Domain::Set(CoreVal::Dynamic(..)) => return true,
                Domain::Set(CoreVal::Static(c)) => {
                    let n = members(c).map_or(usize::MAX, |m| m.len());
                    total = total.saturating_mul(n);
                    if total > 16 {
                        return true;
                    }
                }
            }
        }
        false
    }

    /// Collapses a pure, non-raising existential guard `\E x \in D : P(x)` into a saturating
    /// match-count fold (`<= MULT_CAP_I64`) wrapping the continuation in [`Action::Repeat`]
    #[allow(clippy::too_many_arguments)]
    fn try_repeat_exists(
        &mut self,
        binds: &'a [Bind],
        domains: &[Domain],
        body: &'a Expr,
        env: &Env<'a>,
        k: &Rc<Cont<'a>>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<Option<Action>> {
        let fold_domains: Vec<Domain> = domains
            .iter()
            .map(|d| match d {
                Domain::Set(CoreVal::Static(c)) => {
                    if let Some(ms) = members(c)
                        && let Some((lo, hi)) = contiguous_int_range(&ms)
                    {
                        Domain::Interval {
                            lo: CoreVal::Static(self.tree.int(lo)),
                            hi: CoreVal::Static(self.tree.int(hi)),
                        }
                    } else {
                        d.clone()
                    }
                }
                other @ (Domain::Set(_) | Domain::Interval { .. }) => other.clone(),
            })
            .collect();
        // prove `body` walks as at most one pure, non-raising branch per bound element in action
        // mode (rejecting disjuncts, nested existentials, and branching operator/function calls)
        let assigned = st.primed.iter().flatten().count();
        let done = Rc::new(Cont::Passed(assigned));
        let single_branch = match self.trial(|s| {
            let (_, bound_vals) = s.plan(fold_domains.clone());
            s.looped(|s| {
                let benv = s.bind_members(binds, bound_vals, env, id)?;
                s.region(|s| s.act(body, &benv, done, st.clone()))
            })
            .map(|a| one_path(&a) && !action_raises(&a) && !action_needs_runtime(&a))
        }) {
            Ok(ok) => ok,
            Err(h @ Halt::Halted(_)) => return Err(h),
            Err(Halt::Fails(_) | Halt::Decline(_)) => false,
        };
        if !single_branch {
            return Ok(None);
        }
        let mark = self.b.mark();
        let entries = self.entries;
        self.open();
        let attempt = (|| -> R<Option<Action>> {
            let (plan, bound_vals) = self.plan(fold_domains);
            let zero = CoreVal::Static(self.tree.int(0));
            let one = CoreVal::Static(self.tree.int(1));
            let cap = CoreVal::Static(self.tree.int(warpspec_abi::MULT_CAP_I64 as i32));
            // trial-check the predicate block first so raising or stateful bodies fall back
            let pure = std::cell::Cell::new(true);
            let copies =
                self.fold_loop(zero.clone(), FoldSource::Members(plan), id, |s, acc| {
                    let benv = s.bind_members(binds, bound_vals.clone(), env, id)?;
                    s.open();
                    let pred = s.truth(body, &benv, st, "an existential action")?;
                    let pstmts = s.close();
                    if stmts_may_raise(&pstmts)
                        || crate::pipeline::core_ir::stmts_need_runtime(&pstmts)
                    {
                        pure.set(false);
                    }
                    for stmt in pstmts {
                        s.b.push(stmt);
                    }
                    s.cond(
                        pred,
                        |s| {
                            let room = s.compare(CoreBinOp::Lt, acc.clone(), cap.clone(), id)?;
                            s.cond(
                                room,
                                |s| s.arith(CoreBinOp::Add, acc.clone(), one.clone(), id),
                                |_| Ok(acc.clone()),
                            )
                        },
                        |_| Ok(acc.clone()),
                    )
                })?;
            if !pure.get() {
                return Ok(None);
            }
            let has_any = self.compare(CoreBinOp::Gt, copies.clone(), zero, id)?;
            // only collapse when every path through the continuation generates at most one
            // successor and performs no effects; multi-successor continuations must run per
            // witness to preserve TLC's successor order and stopping counts
            let rest = self.looped(|s| s.branch(|s| s.next_conj(k.clone(), st.clone())))?;
            if !action_at_most_one(&rest) {
                return Ok(None);
            }
            Ok(Some(Action::If {
                cond: has_any,
                then: Box::new(Action::Repeat {
                    copies,
                    body: Box::new(rest),
                }),
                els: Box::new(Action::Disabled),
            }))
        })();
        match attempt {
            Ok(Some(action)) => {
                let stmts = self.close();
                for stmt in stmts {
                    self.b.push(stmt);
                }
                Ok(Some(action))
            }
            Ok(None) => {
                self.close();
                self.entries = entries;
                self.forget(mark);
                Ok(None)
            }
            Err(h @ Halt::Halted(_)) => {
                self.close();
                Err(h)
            }
            Err(_) => {
                self.close();
                self.entries = entries;
                self.forget(mark);
                Ok(None)
            }
        }
    }

    /// `\A` in an action: TLC enumerates every context, binding its tuples, then walks the
    /// first and conses the others onto the conjuncts left, so they run last to second
    fn forall(
        &mut self,
        binds: &'a [Bind],
        body: &'a Expr,
        env: &Env<'a>,
        k: Rc<Cont<'a>>,
        st: St,
        e: &'a Expr,
    ) -> A {
        let id = Some(e.id());
        let domains = if st.mode == Mode::Next {
            self.bind_domains(binds, env, &st, id)?
        } else {
            // Init runs over listed members alone
            (self.bind_sets(binds, env, &st, id)?.into_iter())
                .map(Domain::Set)
                .collect()
        };
        let Some(statics) = static_domains(&domains) else {
            return self.forall_loop((binds, domains), body, env, k, st, id);
        };
        let contexts = self.contexts(&statics)?;
        let mut envs = Vec::with_capacity(contexts.len());
        for ctx in &contexts {
            envs.push(self.bind_context(binds, ctx, env, id)?);
        }
        let Some((first, rest)) = envs.split_first() else {
            return self.next_conj(k, st);
        };
        // consing the others in enumeration order leaves the last innermost-first
        let k = rest
            .iter()
            .fold(k, |k, benv| Rc::new(Cont::Then(body, benv.clone(), k)));
        let k = Rc::new(Cont::Then(body, first.clone(), k));
        self.next_conj(k, st)
    }

    /// `\A` over sets known only at run time, for a body that assigns no variable. Each way it
    /// has of holding for every member is a path of its own, and as all of them give one
    /// successor, the rest runs as often as there are ways. TLC walks the members in another
    /// order, so an error in one is not known to be reached
    fn forall_loop(
        &mut self,
        (binds, domains): (&'a [Bind], Vec<Domain>),
        body: &'a Expr,
        env: &Env<'a>,
        k: Rc<Cont<'a>>,
        st: St,
        id: Option<ExprId>,
    ) -> A {
        if st.mode != Mode::Next {
            return unsupported("a universal action over a set known only at run time in Init");
        }
        let assigned = |st: &St| st.primed.iter().flatten().count();
        let done = Rc::new(Cont::Passed(assigned(&st)));
        let passes = |s: &mut Self, members: Vec<CoreVal>| {
            let benv = s.bind_members(binds, members, env, id)?;
            s.region(|s| s.act(body, &benv, done.clone(), st.clone()))
        };
        // one path for each member at most is a test, which stops at the first that fails
        let single = self.trial(|s| {
            let (_, members) = s.plan(domains.clone());
            s.looped(|s| passes(s, members)).map(|a| one_path(&a))
        })?;
        let ways = self.order_free(false, id, |s| {
            let (plan, members) = s.plan(domains);
            if single {
                let acc = s.b.fresh_temp(Sort::Bool);
                let body = s.looped(|s| {
                    s.block(|s| {
                        let search = passes(s, members)?;
                        Ok(s.witness(Seek::Any, search))
                    })
                })?;
                s.b.push(Stmt::quantifier(acc, true, plan, body));
                return Ok(CoreVal::Dynamic(acc, Sort::Bool));
            }
            let one = CoreVal::Static(s.tree.int(1));
            s.fold_loop(one, FoldSource::Members(plan), id, |s, acc| {
                let zero = CoreVal::Static(s.tree.int(0));
                let none = s.eq(acc.clone(), zero.clone(), id)?;
                s.cond(
                    none,
                    |_| Ok(zero),
                    |s| {
                        let search = passes(s, members.clone())?;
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
        if single {
            return self.guarded(ways, k, st);
        }
        let lo = CoreVal::Static(self.tree.int(1));
        let (bound, _) = self.bound(Domain::Interval { lo, hi: ways });
        let body = self.looped(|s| s.region(|s| s.next_conj(k, st)))?;
        Ok(Action::ForEach {
            plan: IterPlan {
                bounds: vec![bound],
            },
            body: Box::new(body),
        })
    }

    /// The parts of `UNCHANGED x` in order, through tuples and the definitions that name them:
    /// each variable, and each other expression, which TLC compares with its primed value
    fn unchanged_parts(&mut self, x: &'a Expr, env: &Env<'a>, st: &St) -> R<Rc<[Same<'a>]>> {
        let mut parts = Vec::new();
        self.tuple_parts(x, env, &mut parts)?;
        let mut out = Vec::with_capacity(parts.len());
        for (x, env) in parts {
            if let ExprKind::Var(v) = &x.kind {
                out.push(Same::Var(*v));
            } else if let ExprKind::Fresh(f) = &x.kind {
                if (f.slot as usize) < st.primed.len() {
                    out.push(Same::Apart(VarId::from_index(f.slot as usize), &f.sub, env));
                } else {
                    out.extend(self.unchanged_parts(&f.sub, &env, st)?.iter().cloned());
                }
            } else {
                out.push(Same::Whole(x, env));
            }
        }
        Ok(out.into())
    }

    /// The parts of an `UNCHANGED` from `at` on: a variable the path has not assigned gets its
    /// value, and any other part has to equal its own for TLC to look at the next
    fn unchanged(
        &mut self,
        parts: Rc<[Same<'a>]>,
        at: usize,
        e: &'a Expr,
        k: Rc<Cont<'a>>,
        mut st: St,
    ) -> A {
        if st.mode != Mode::Next {
            return unsupported("UNCHANGED outside Next");
        }
        for (i, part) in parts.iter().enumerate().skip(at) {
            let (slot, now) = match part {
                Same::Var(v) => {
                    if let Some(cur) = &st.current {
                        if st.primed[v.index()].is_none() {
                            if let Some(val) = &cur.values[v.index()] {
                                st.primed[v.index()] = Some(val.clone());
                                st.deferred[v.index()] = cur.deferred[v.index()].clone();
                                continue;
                            }
                            if cur.deferred[v.index()].is_none() {
                                return unsupported(
                                    "UNCHANGED on a variable unassigned before \\cdot",
                                );
                            }
                        }
                        (*v, self.read_mid(cur, *v, Some(e.id()))?)
                    } else {
                        let sort = self.var_sort(*v);
                        let now = match self.fixed.get(v) {
                            Some(x) => CoreVal::Static(x.clone()),
                            None => self.bind(CoreExpr::ReadVar(*v), sort),
                        };
                        (*v, now)
                    }
                }
                Same::Apart(v, sub, env) => (*v, self.value(sub, env, &st)?),
                Same::Whole(x, env) => {
                    let same = self.unchanged_value(x, env, &st)?;
                    let k = Rc::new(Cont::Unchanged(parts.clone(), i + 1, e, k));
                    return self.guarded(same, k, st);
                }
            };
            match st.primed[slot.index()].clone() {
                None => st.primed[slot.index()] = Some(now),
                // a variable assigned earlier on the path compares its value with the
                // current one
                Some(x) => {
                    let same = self.eq(x, now, Some(e.id()))?;
                    let k = Rc::new(Cont::Unchanged(parts.clone(), i + 1, e, k));
                    return self.guarded(same, k, st);
                }
            }
        }
        self.next_conj(k, st)
    }

    /// The end of a path: an incomplete successor, or a complete one judged by CONSTRAINT and
    /// then ACTION_CONSTRAINT in order
    fn candidate(&mut self, st: St) -> A {
        self.charge(st.primed.len())?;
        if let Some(v) = st.primed.iter().position(Option::is_none) {
            let name = self.input.program.var_name(VarId::from_index(v)).to_owned();
            return match st.mode {
                Mode::Init => self.fail(
                    FaultCause::EvalError,
                    format!("The variable {name} was not initialized by the initial predicate"),
                    None,
                ),
                Mode::Next
                | Mode::State
                | Mode::View
                | Mode::Candidate
                | Mode::Step
                | Mode::Primed
                | Mode::Atom
                | Mode::Edge
                | Mode::Post => {
                    let site = self.site(
                        FaultCause::EvalError,
                        format!(
                            "Successor state is not completely specified by the next-state \
                             action: {name} is unassigned"
                        ),
                        None,
                    );
                    Ok(Action::Generate(Generated::Incomplete {
                        assigned: st.primed,
                        site,
                    }))
                }
            };
        }
        let state: Vec<CoreVal> = st.primed.into_iter().flatten().collect();
        self.open();
        // a register holds the value as the variable's stored form does
        let state: Vec<CoreVal> = (state.into_iter().enumerate())
            .map(|(i, v)| {
                let sort = self.var_sort(VarId::from_index(i));
                match self.has_arena() {
                    true => self.convert(v, &sort, None),
                    false => v,
                }
            })
            .collect();
        let stmts = self.close();
        let checks = &self.input.checks;
        let mut cs: Vec<(&'a Expr, FaultStage, Mode)> = checks
            .constraints
            .iter()
            .map(|c| (c.expr, FaultStage::Constraint, Mode::Candidate))
            .collect();
        let phase = match st.mode {
            Mode::Init => EffectPhase::InitCheck,
            Mode::Next
            | Mode::State
            | Mode::View
            | Mode::Candidate
            | Mode::Step
            | Mode::Primed
            | Mode::Atom
            | Mode::Edge
            | Mode::Post => {
                cs.extend(
                    checks
                        .action_constraints
                        .iter()
                        .map(|c| (c.expr, FaultStage::ActionConstraint, Mode::Step)),
                );
                EffectPhase::Successor
            }
        };
        let before = std::mem::replace(&mut self.phase, phase);
        let judge = self.judge(&cs, &state, &st.deferred);
        self.phase = before;
        let judge = judge?;
        Ok(prefix(
            stmts,
            Action::Generate(Generated::Complete { state, judge }),
        ))
    }

    /// Whether `e` is a side-effect-free lazy set intersection (both sides non-reducible) or
    /// lazy set union (at least one side non-reducible) whose element-comparison fault TLC
    /// defers until the assigned variable is read or fingerprinted
    fn is_lazy_set_expr(&self, e: &'a Expr, env: &Env<'a>, depth: u32) -> bool {
        if depth > 16 || self.facts.effects.at(e.id()).any() {
            return false;
        }
        if let ExprKind::Label(x) = &e.kind {
            return self.is_lazy_set_expr(x, env, depth + 1);
        }
        if let ExprKind::Let(g, body) = &e.kind {
            let env = let_frame(g, env);
            return self.is_lazy_set_expr(body, &env, depth + 1);
        }
        if let ExprKind::Builtin(BuiltinId::Intersect, args) = &e.kind
            && args.len() == 2
        {
            return self.form(&args[0], env).reduces() == Some(false)
                && self.form(&args[1], env).reduces() == Some(false);
        }
        if let ExprKind::Builtin(BuiltinId::Union, args) = &e.kind
            && args.len() == 2
        {
            return self.form(&args[0], env).reduces() == Some(false)
                || self.form(&args[1], env).reduces() == Some(false);
        }
        if let ExprKind::Call(op, args) = &e.kind
            && args.is_empty()
            && !self.input.program.ops[*op].rec_fn
        {
            return self.is_lazy_set_expr(&self.input.program.ops[*op].body, &None, depth + 1);
        }
        if let ExprKind::Local(slot) = &e.kind {
            return match lookup(env, *slot) {
                Some((Bound::Let(def), at)) if def.params.is_empty() => {
                    self.is_lazy_set_expr(&def.body, &at, depth + 1)
                }
                Some((Bound::Lazy(x, xenv), _)) => self.is_lazy_set_expr(x, &xenv, depth + 1),
                Some((Bound::Let(_) | Bound::Op(_) | Bound::Val(_), _)) | None => false,
            };
        }
        false
    }

    /// Evaluates a lazy `\cap` or `\cup` assignment RHS, deferring a TLC element-comparison
    /// fault between two sets only where TLC itself builds a lazy `SetCapValue` or `SetCupValue`
    fn eval_lazy_assign(
        &mut self,
        e: &'a Expr,
        env: &Env<'a>,
        st: &St,
    ) -> R<(CoreVal, Option<DeferredFault>)> {
        let id = Some(e.id());
        if let ExprKind::Label(x) = &e.kind {
            return self.eval_lazy_assign(x, env, st);
        }
        if let ExprKind::Let(g, body) = &e.kind {
            let env = let_frame(g, env);
            return self.eval_lazy_assign(body, &env, st);
        }
        if let ExprKind::Call(op, args) = &e.kind
            && args.is_empty()
            && !self.input.program.ops[*op].rec_fn
            && matches!(
                application(self.input, e, Entry::Value)?,
                Application::Operator(OperatorCall::Global(..))
            )
        {
            let body = &self.input.program.ops[*op].body;
            return self.unfold(|s| s.eval_lazy_assign(body, &None, st));
        }
        if let ExprKind::Local(slot) = &e.kind {
            return match lookup(env, *slot) {
                Some((Bound::Let(def), at)) if def.params.is_empty() => {
                    self.no_let_effects(def)?;
                    self.unfold(|s| s.eval_lazy_assign(&def.body, &at, st))
                }
                Some((Bound::Lazy(x, xenv), _)) => self.eval_lazy_assign(x, &xenv, st),
                Some((Bound::Let(_) | Bound::Op(_) | Bound::Val(_), _)) | None => {
                    self.value(e, env, st).map(|v| (v, None))
                }
            };
        }
        if let ExprKind::Builtin(b @ (BuiltinId::Intersect | BuiltinId::Union), args) = &e.kind
            && args.len() == 2
        {
            let lazy_here = if *b == BuiltinId::Intersect {
                self.form(&args[0], env).reduces() == Some(false)
                    && self.form(&args[1], env).reduces() == Some(false)
            } else {
                self.form(&args[0], env).reduces() == Some(false)
                    || self.form(&args[1], env).reduces() == Some(false)
            };
            if !lazy_here {
                return self.value(e, env, st).map(|v| (v, None));
            }
            let (va, fa) = self.eval_lazy_assign(&args[0], env, st)?;
            let (vb, fb) = self.eval_lazy_assign(&args[1], env, st)?;
            let is_set = |v: &CoreVal| match v {
                CoreVal::Static(c) => members(c).is_some(),
                CoreVal::Dynamic(_, Sort::Set(_)) => true,
                CoreVal::Dynamic(..) => false,
            };
            if fa.is_some() || fb.is_some() {
                if is_set(&va) && is_set(&vb) {
                    let empty = self.op(self.tree.set(Vec::new()), FaultCause::EvalError, id)?;
                    return Ok((CoreVal::Static(empty), fa.or(fb)));
                }
                let fault = fa.or(fb).expect("checked deferred fault");
                return self.fail(fault.cause, fault.label, fault.expr);
            }
            if let (CoreVal::Static(ca), CoreVal::Static(cb)) = (&va, &vb) {
                let res = if *b == BuiltinId::Intersect {
                    ops::intersect::<_, OpError>(self.tree, ca, cb)
                } else {
                    ops::union::<_, OpError>(self.tree, ca, cb)
                };
                return match res {
                    Ok(v) => Ok((CoreVal::Static(v), None)),
                    Err(OpError::Tlc(f)) if members(ca).is_some() && members(cb).is_some() => {
                        let empty =
                            self.op(self.tree.set(Vec::new()), FaultCause::EvalError, id)?;
                        Ok((
                            CoreVal::Static(empty),
                            Some(DeferredFault {
                                cause: FaultCause::EvalError,
                                label: f.to_string(),
                                expr: id,
                            }),
                        ))
                    }
                    Err(OpError::Tlc(f)) => self.fail(FaultCause::EvalError, f.to_string(), id),
                    Err(OpError::Decline(d)) => {
                        if let (Some(xs), Some(ys)) = (members(ca), members(cb))
                            && !xs.is_empty()
                            && !ys.is_empty()
                            && xs
                                .iter()
                                .all(|x| ys.iter().all(|y| always_incomparable_in_set(x, y)))
                        {
                            let empty =
                                self.op(self.tree.set(Vec::new()), FaultCause::EvalError, id)?;
                            return Ok((
                                CoreVal::Static(empty),
                                Some(DeferredFault {
                                    cause: FaultCause::EvalError,
                                    label: d.to_string(),
                                    expr: id,
                                }),
                            ));
                        }
                        Err(decline(d, id).into())
                    }
                    Err(OpError::Stop(stop)) => Err(
                        crate::pipeline::types::DeclineReason::ResourceLimit { expr: id, stop }
                            .into(),
                    ),
                };
            }
            return self.value(e, env, st).map(|v| (v, None));
        }
        self.value(e, env, st).map(|v| (v, None))
    }

    /// The constraints `cs` on the candidate `state`, in order: a false one prunes it with no
    /// later one evaluated
    fn judge(
        &mut self,
        cs: &[(&'a Expr, FaultStage, Mode)],
        state: &[CoreVal],
        deferred: &[Option<DeferredFault>],
    ) -> R<Judge> {
        let Some(((c, stage, mode), rest)) = cs.split_first() else {
            if let Some(fault) = deferred.iter().flatten().next() {
                let site = self.site(fault.cause, fault.label.clone(), fault.expr);
                return Ok(Judge::Raise(site));
            }
            return Ok(Judge::Keep);
        };
        let st = St {
            mode: *mode,
            current: None,
            primed: state.iter().cloned().map(Some).collect(),
            deferred: deferred.to_vec(),
        };
        let entries = self.entries;
        self.open();
        let before = std::mem::replace(&mut self.stage, *stage);
        // a path that stops belongs to the constraint's stage, so its site is made in it
        let r = match self.truth(c, &None, &st, "a constraint") {
            Ok(v) => Ok(v),
            Err(h) => Err(self.closed(h)),
        };
        self.stage = before;
        let check_stmts = self.close();
        let guarded = stmts_may_raise(&check_stmts);
        let pruned_checked = !self.input.checks.invariants.is_empty()
            || !self.input.checks.init.is_empty()
            || !self.input.checks.action.is_empty();
        let has_deferred = deferred.iter().any(Option::is_some);
        let j = match r {
            Ok(v) => match static_bool(&v) {
                Some(true) if guarded => self.conditional(|s| s.judge(rest, state, deferred)),
                Some(true) => self.judge(rest, state, deferred),
                Some(false) if has_deferred && pruned_checked => {
                    unsupported("deferred lazy set on a pruned state with checks")
                }
                Some(false) => Ok(Judge::Prune),
                None if has_deferred && pruned_checked => {
                    unsupported("deferred lazy set on a pruned state with checks")
                }
                None => {
                    self.open();
                    let then = self.conditional(|s| s.judge(rest, state, deferred));
                    let stmts = self.close();
                    then.map(|then| Judge::If {
                        cond: v,
                        then: Box::new(judge_prefix(stmts, then)),
                        els: Box::new(Judge::Prune),
                    })
                }
            },
            Err(f) => f.map(Fails::judge),
        };
        self.entries = entries;
        j.map(|j| judge_prefix(check_stmts, j))
    }

    #[inline(never)]
    fn start_compose(
        &mut self,
        expr: &'a Expr,
        a: &'a Expr,
        b: &'a Expr,
        env: &Env<'a>,
        k: Rc<Cont<'a>>,
        st: St,
    ) -> R<Action> {
        if let Some(why) = self.input.config.jvm.cdot_disabled() {
            let site = self.site(
                FaultCause::EvalError,
                format!(
                    "The current version of TLC does not support action composition ({why}). \
                     An incomplete implementation can be enabled via the tlc2.tool.impl.Tool.cdot=true java property."
                ),
                Some(expr.id()),
            );
            return Ok(Action::Raise(site));
        }
        if st.mode != Mode::Next
            || self.composed
            || !matches!(k.as_ref(), Cont::Done)
            || st.primed.iter().any(Option::is_some)
            || !self.input.checks.constraints.is_empty()
            || !self.input.checks.action_constraints.is_empty()
            || self.input.plan.view.is_some()
            || crate::pipeline::analysis::has_properties(self.input)
        {
            return Err(Halt::Decline(super::Doubt::whole(
                DeclineReason::UnsupportedFeature {
                    why: "an unsupported action composition".into(),
                },
            )));
        }
        if self.expr_has_compose(a, env, 0) || self.expr_has_compose(b, env, 0) {
            return Err(Halt::Decline(super::Doubt::whole(
                DeclineReason::UnsupportedFeature {
                    why: "nested action composition".into(),
                },
            )));
        }
        let outer_composed = self.composed;
        let mid_st = St {
            mode: Mode::Next,
            current: st.current.clone(),
            primed: vec![None; self.vars()],
            deferred: vec![None; self.vars()],
        };
        // TLC collects every intermediate state of `A` before running `B` on any of them;
        // inline CPS only preserves TLC's error and state-count order when `A` has at most
        // one path per current state
        self.composed = true;
        let probe =
            self.trial(|s| s.region(|s| s.act(a, env, Rc::new(Cont::Found), mid_st.clone())));
        match probe {
            Ok(act) if one_path(&act) => {}
            Ok(_) => {
                self.composed = outer_composed;
                return Err(Halt::Decline(super::Doubt::whole(
                    DeclineReason::UnsupportedFeature {
                        why: "multi-successor action composition".into(),
                    },
                )));
            }
            Err(h) => {
                self.composed = outer_composed;
                return Err(h);
            }
        }
        let next_k = Rc::new(Cont::Compose(Box::new(ComposeCont {
            second: b,
            env: env.clone(),
            outer_primed: st.primed,
            outer_deferred: st.deferred,
            outer_current: st.current,
            outer_composed,
            rest: k,
        })));
        let res = self.act(a, env, next_k, mid_st);
        self.composed = outer_composed;
        res
    }

    #[inline(never)]
    fn finish_compose(&mut self, comp: &ComposeCont<'a>, st: St) -> R<Action> {
        self.next_mid += 1;
        let mid = MidState {
            id: self.next_mid,
            values: st.primed.into(),
            deferred: st.deferred.into(),
        };
        let end_k = Rc::new(Cont::EndCompose {
            outer_current: comp.outer_current.clone(),
            outer_composed: comp.outer_composed,
            rest: comp.rest.clone(),
        });
        let b_st = St {
            mode: Mode::Next,
            current: Some(mid),
            primed: comp.outer_primed.clone(),
            deferred: comp.outer_deferred.clone(),
        };
        // TLC counts each intermediate state of `A \cdot B` as generated (and against
        // deadlock) before running `B`; emit a pruned ghost of the current state first
        let ghost_state: Vec<CoreVal> = (0..self.vars())
            .map(|i| {
                let v = VarId::from_index(i);
                let sort = self.var_sort(v);
                self.bind(CoreExpr::ReadVar(v), sort)
            })
            .collect();
        let ghost = Action::Generate(Generated::Complete {
            state: ghost_state,
            judge: Judge::Prune,
        });
        let b_act = self.region(|s| s.act(comp.second, &comp.env, end_k, b_st))?;
        if action_may_fail(&b_act) {
            return Err(Halt::Decline(super::Doubt::whole(
                DeclineReason::UnsupportedFeature {
                    why: "an action composition whose second action may fail".into(),
                },
            )));
        }
        self.used_compose = true;
        Ok(Action::Choose(vec![ghost, b_act]))
    }

    /// Whether `e` (unfolding calls and local bindings up to a fixed depth) reaches a nested
    /// `\cdot` expression
    fn expr_has_compose(&self, e: &'a Expr, env: &Env<'a>, depth: u32) -> bool {
        if depth > 32 {
            return true;
        }
        let next = depth + 1;
        if matches!(&e.kind, ExprKind::Compose(..)) {
            return true;
        }
        if let ExprKind::Call(op, args) = &e.kind {
            let def = &self.input.program.ops[*op];
            return args.iter().any(|a| self.expr_has_compose(a, env, next))
                || self.expr_has_compose(&def.body, &None, next);
        }
        if let ExprKind::Local(slot) = &e.kind {
            return match lookup(env, *slot) {
                Some((Bound::Lazy(x, xenv), _)) => self.expr_has_compose(x, &xenv, next),
                Some((Bound::Let(def), at)) => self.expr_has_compose(&def.body, &at, next),
                Some((Bound::Val(_) | Bound::Op(_), _)) | None => false,
            };
        }
        if let ExprKind::CallLocal(slot, args) = &e.kind {
            return args.iter().any(|a| self.expr_has_compose(a, env, next))
                || match lookup(env, *slot) {
                    Some((Bound::Let(def), at)) => self.expr_has_compose(&def.body, &at, next),
                    Some((Bound::Op(Callable::Global(op)), _)) => {
                        self.expr_has_compose(&self.input.program.ops[op].body, &None, next)
                    }
                    Some((Bound::Op(Callable::Lambda(l, lenv)), _)) => {
                        self.expr_has_compose(&l.body, &lenv, next)
                    }
                    Some((Bound::Op(Callable::Let(def, denv)), _)) => {
                        self.expr_has_compose(&def.body, &denv, next)
                    }
                    Some((Bound::Val(_) | Bound::Lazy(..), _)) | None => false,
                };
        }
        if let ExprKind::Let(g, body) = &e.kind {
            let lenv = let_frame(g, env);
            return g
                .defs
                .iter()
                .any(|d| self.expr_has_compose(&d.body, &lenv, next))
                || self.expr_has_compose(body, &lenv, next);
        }
        let mut found = false;
        e.each_child(&mut |c| {
            if !found && self.expr_has_compose(c, env, next) {
                found = true;
            }
        });
        found
    }
}

/// Whether `a` may raise a fault or emit an incomplete successor on some path
fn action_may_fail(a: &Action) -> bool {
    if action_raises(a) {
        return true;
    }
    match a {
        Action::Disabled | Action::Found => false,
        Action::Raise(_) => true,
        Action::Generate(Generated::Incomplete { .. }) => true,
        Action::Generate(Generated::Complete { judge, .. }) => judge_may_fail(judge),
        Action::Do(_, body) | Action::ForEach { body, .. } | Action::Repeat { body, .. } => {
            action_may_fail(body)
        }
        Action::If { then, els, .. } => action_may_fail(then) || action_may_fail(els),
        Action::Choose(xs) => xs.iter().any(action_may_fail),
    }
}

fn judge_may_fail(j: &Judge) -> bool {
    match j {
        Judge::Keep | Judge::Prune => false,
        Judge::Raise(_) => true,
        Judge::Do(stmts, rest) => stmts_may_raise(stmts) || judge_may_fail(rest),
        Judge::If { then, els, .. } => judge_may_fail(then) || judge_may_fail(els),
    }
}

/// Leading `ReadVar(v) == Static(c)` guard on a guarded action `If { cond, then, els: Disabled }`
fn leading_var_eq(a: &Action) -> Option<(VarId, &CanonValue)> {
    let Action::Do(stmts, rest) = a else {
        return None;
    };
    if stmts_may_raise(stmts) {
        return None;
    }
    let Action::If {
        cond: CoreVal::Dynamic(cond_tmp, _),
        els,
        ..
    } = rest.as_ref()
    else {
        return None;
    };
    if !matches!(els.as_ref(), Action::Disabled) {
        return None;
    }
    let mut eq_def = None;
    for s in stmts {
        if let Stmt::Let {
            dst,
            def: Def::Expr(CoreExpr::Binary(CoreBinOp::Eq, lhs, rhs)),
            ..
        } = s
            && *dst == *cond_tmp
        {
            eq_def = Some((lhs, rhs));
        }
    }
    let (lhs, rhs) = eq_def?;
    let (var_tmp, lit) = match (lhs, rhs) {
        (CoreVal::Dynamic(t, _), CoreVal::Static(c))
        | (CoreVal::Static(c), CoreVal::Dynamic(t, _)) => (*t, c),
        (CoreVal::Static(_), CoreVal::Static(_)) | (CoreVal::Dynamic(..), CoreVal::Dynamic(..)) => {
            return None;
        }
    };
    for s in stmts {
        if let Stmt::Let {
            dst,
            def: Def::Expr(CoreExpr::ReadVar(v)),
            ..
        } = s
            && *dst == var_tmp
        {
            return Some((*v, lit));
        }
    }
    None
}

/// Whether every synthetic compose-ghost (`Judge::Prune`) in `next` cannot precede a failing
/// action on the same state, keeping compiled claim emissions aligned with the interpreter
pub(super) fn compose_ghost_safe(next: &[Slot]) -> bool {
    fn contradicts(a: Option<(VarId, &CanonValue)>, b: Option<(VarId, &CanonValue)>) -> bool {
        matches!((a, b), (Some((v1, c1)), Some((v2, c2))) if v1 == v2 && c1 != c2)
    }

    fn check(a: &Action, may_fail_after: bool) -> bool {
        match a {
            Action::Disabled | Action::Found | Action::Raise(_) => true,
            Action::Generate(Generated::Complete {
                judge: Judge::Prune,
                ..
            }) => !may_fail_after,
            Action::Generate(
                Generated::Complete {
                    judge: Judge::Keep | Judge::Raise(_) | Judge::Do(..) | Judge::If { .. },
                    ..
                }
                | Generated::Incomplete { .. },
            ) => true,
            Action::Do(_, body) => check(body, may_fail_after),
            Action::If { then, els, .. } => {
                check(then, may_fail_after) && check(els, may_fail_after)
            }
            Action::ForEach { body, .. } | Action::Repeat { body, .. } => {
                check(body, may_fail_after || action_may_fail(body))
            }
            Action::Choose(xs) => {
                for (i, x) in xs.iter().enumerate() {
                    let guard_i = leading_var_eq(x);
                    let later_fails = xs[i + 1..]
                        .iter()
                        .any(|y| action_may_fail(y) && !contradicts(guard_i, leading_var_eq(y)));
                    if !check(x, may_fail_after || later_fails) {
                        return false;
                    }
                }
                true
            }
        }
    }

    for (i, slot) in next.iter().enumerate() {
        let guard_i = leading_var_eq(&slot.body);
        let later_fails = next[i + 1..].iter().any(|other| {
            action_may_fail(&other.body) && !contradicts(guard_i, leading_var_eq(&other.body))
        });
        if !check(&slot.body, later_fails) {
            return false;
        }
    }
    true
}

/// If `ms` is a non-empty contiguous ascending sequence of integers `lo..=hi`, returns `(lo, hi)`
fn contiguous_int_range(ms: &[CanonValue]) -> Option<(i32, i32)> {
    let Node::Int(first) = ms.first()?.node() else {
        return None;
    };
    let mut prev = first;
    for m in &ms[1..] {
        let Node::Int(i) = m.node() else {
            return None;
        };
        if i != prev.checked_add(1)? {
            return None;
        }
        prev = i;
    }
    Some((first, prev))
}

/// Whether TLC's `compareTo` (called during set normalization) always raises an evaluation
/// error on `(x, y)` in either receiver order: distinct non-model value classes
fn always_incomparable_in_set(x: &CanonValue, y: &CanonValue) -> bool {
    let class = |v: &CanonValue| match v.node() {
        Node::Bool(_) => Some(0u8),
        Node::Int(_) => Some(1),
        Node::Str(_) => Some(2),
        Node::Set(_) => Some(3),
        Node::Seq(_) | Node::Rec(_) | Node::Fun(_) => Some(4),
        Node::Model(_) => None,
    };
    matches!((class(x), class(y)), (Some(a), Some(b)) if a != b)
}

/// Whether any statement in `stmts` can raise a fault, guarding later constraints
fn stmts_may_raise(stmts: &[Stmt]) -> bool {
    stmts.iter().any(|s| match s {
        Stmt::Check { .. } => true,
        Stmt::If { then, els, .. } => block_may_raise(then) || block_may_raise(els),
        Stmt::Fold { body, .. } => block_may_raise(body),
        Stmt::Witness { .. } => true,
        Stmt::Let { .. } | Stmt::Effect { .. } => false,
    })
}

fn block_may_raise(b: &super::Block) -> bool {
    stmts_may_raise(&b.stmts)
        || match &b.end {
            super::End::Yield(_) => false,
            super::End::Raise(_) => true,
            super::End::If { then, els, .. } => block_may_raise(then) || block_may_raise(els),
        }
}

/// Whether every execution path through `a` generates at most one successor
fn action_at_most_one(a: &Action) -> bool {
    match a {
        Action::Disabled | Action::Raise(_) | Action::Generate(_) | Action::Found => true,
        Action::Do(_, body) | Action::Repeat { body, .. } => action_at_most_one(body),
        Action::If { then, els, .. } => action_at_most_one(then) && action_at_most_one(els),
        Action::Choose(xs) => xs.len() <= 1 && xs.iter().all(action_at_most_one),
        Action::ForEach { .. } => false,
    }
}
