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
//! The analysis proves which continuations test a Boolean and which still branch
//! after the last assignment, including TLC's warning setting

#![deny(clippy::wildcard_enum_match_arm)]

use std::rc::Rc;

use crate::pipeline::analysis::{Application, OperatorCall};
use warpspec_abi::{FaultCause, FaultStage};
use warpspec_sema::evaluation::{AfterAssigned, Walk};
use warpspec_sema::hir::{Bind, Expr, ExprKind, VarId};
use warpspec_value::canon::{CanonValue, Reader, ops};

use super::env::{Bound, Callable, Env, let_frame, lookup};
use super::sets::{Stream, push_frames};
use super::value::KnownCall;
use super::{Cover, Fails, Halt, Mode, R, Spec, St, judge_prefix, prefix, sorts, static_bool};
use crate::pipeline::core_ir::{
    Action, Bound as PlanBound, CoreBinOp, CoreExpr, CoreVal, Domain, EffectPhase, Generated,
    IterPlan, Judge, Sort,
};
use crate::pipeline::types::DeclineReason;

/// The region a walk builds, or why the check is declined
type A = Result<Action, DeclineReason>;

fn unsupported(why: &str) -> A {
    Err(DeclineReason::UnsupportedFeature { why: why.into() })
}

/// One alternative, none, or a choice between several in order
fn choose(mut alts: Vec<Action>) -> Action {
    match alts.len() {
        0 => Action::Disabled,
        1 => alts.pop().expect("one alternative"),
        _ => Action::Choose(alts),
    }
}

/// The conjuncts a path still has to evaluate, innermost first
enum Cont<'a> {
    /// The successor is generated
    Done,
    /// The path is a witness of the ENABLED it searches
    Found,
    Then(&'a Expr, Env<'a>, Rc<Cont<'a>>),
    /// The part of `<<A>>_v` after A: v has another value in the successor, as far as the path
    /// has assigned it, than in the current state
    Changed(&'a Expr, Env<'a>, Rc<Cont<'a>>),
}

/// How many paths of `action` reach the end of the walk, where nothing it does is known only
/// at run time
fn found(action: &Action) -> Option<usize> {
    match action {
        Action::Disabled => Some(0),
        Action::Found => Some(1),
        Action::Choose(alternatives) => alternatives.iter().map(found).sum(),
        Action::Do(..)
        | Action::Raise(_)
        | Action::If { .. }
        | Action::ForEach { .. }
        | Action::Generate(_) => None,
    }
}

impl<'a> Spec<'a> {
    /// The region a value walk that stopped ends its path with
    fn halted(&mut self, h: Halt) -> A {
        self.fails(h).map(Fails::action)
    }

    /// Init or one predicate in the scope frozen when startup split Next
    pub(super) fn action_root(&mut self, e: &'a Expr, env: &Env<'a>, st: St) -> A {
        self.rooted(e, env, Rc::new(Cont::Done), st)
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
        let st = St {
            mode: Mode::Next,
            primed: vec![None; self.vars()],
        };
        let after = std::mem::replace(&mut self.after_assigned, AfterAssigned::Walk);
        let searching = std::mem::replace(&mut self.searching, true);
        let changing = std::mem::replace(&mut self.changing, false);
        let search = self.rooted(act, env, k, st);
        self.after_assigned = after;
        self.searching = searching;
        self.changing = changing;
        search
    }

    /// The region of the action `e` followed by `k`, split over the current states its static
    /// enumeration reads
    fn rooted(&mut self, e: &'a Expr, env: &Env<'a>, k: Rc<Cont<'a>>, st: St) -> A {
        let mut cases = Vec::new();
        if st.mode == Mode::Next {
            let mut count = 1usize;
            let reads = self.applications.domain_reads.get(&e.id());
            for i in 0..self.vars() {
                let v = VarId::from_index(i);
                // an ENABLED inside a check already split on this variable
                if self.current.contains_key(&v) {
                    continue;
                }
                let dynamic_read = self.var_sort(v) == Sort::Dynamic
                    && self
                        .applications
                        .value_reads
                        .get(&e.id())
                        .is_some_and(|vs| vs.contains(&v));
                if !reads.is_some_and(|vs| vs.contains(&v)) && !dynamic_read {
                    continue;
                }
                if let Some(Some(Cover::Exact(values))) = self.generated.get(v.index())
                    && !values.is_empty()
                {
                    count = count.saturating_mul(values.len());
                    if count > super::STATE_CASES {
                        return unsupported(
                            "too many current states for static domain enumeration",
                        );
                    }
                    cases.push((v, values.as_slice()));
                }
            }
        }
        self.region(|s| s.split_current(&cases, e, env, &k, st))
    }

    /// Branch on the pre-state, not on the name of a LET. A primed use of that
    /// same definition still evaluates against the assignments on its own path
    fn split_current(
        &mut self,
        cases: &[(VarId, &[CanonValue])],
        e: &'a Expr,
        env: &Env<'a>,
        k: &Rc<Cont<'a>>,
        st: St,
    ) -> A {
        let Some((&(v, values), rest)) = cases.split_first() else {
            return self.act(e, env, k.clone(), st);
        };
        let branch = |s: &mut Self, value: &CanonValue| {
            s.current.insert(v, value.clone());
            let result = s.region(|s| s.split_current(rest, e, env, k, st.clone()));
            s.current.remove(&v);
            result
        };
        // the exact cover is exhaustive, so the last arm needs no test
        let (last, others) = values.split_last().expect("nonempty exact cover");
        let mut action = branch(self, last)?;
        if !others.is_empty() {
            let read = self.b.bind(CoreExpr::ReadVar(v), self.var_sort(v));
            for value in others.iter().rev() {
                // discriminate the proven alternatives by canonical identity, never by TLC's
                // partial equality on values that may have different shapes
                let cond = if self.var_sort(v) == Sort::Dynamic {
                    self.b.bind(
                        CoreExpr::Binary(
                            CoreBinOp::Eq,
                            read.clone(),
                            CoreVal::Static(value.clone()),
                        ),
                        Sort::Bool,
                    )
                } else {
                    match self.eq(read.clone(), CoreVal::Static(value.clone()), Some(e.id())) {
                        Ok(c) => c,
                        Err(h) => return self.halted(h),
                    }
                };
                action = Action::If {
                    cond,
                    then: Box::new(branch(self, value)?),
                    els: Box::new(action),
                };
            }
        }
        Ok(action)
    }

    /// Runs `f` in a scope of its own: the statements it wrote come before the region it
    /// gives
    fn region(&mut self, f: impl FnOnce(&mut Self) -> A) -> A {
        self.b.open();
        let r = f(self);
        let stmts = self.b.close();
        r.map(|a| prefix(stmts, a))
    }

    /// An operator call's body walked as an action, one unfolding deeper
    fn unfold_act(&mut self, f: impl FnOnce(&mut Self) -> A) -> A {
        match self.unfold(|s| f(s).map_err(Halt::Decline)) {
            Ok(a) => Ok(a),
            Err(h) => self.halted(h),
        }
    }

    /// The call `e` of `c` walked as an action, each way it may go in a region of its own
    fn call_act(
        &mut self,
        e: &'a Expr,
        c: &Callable<'a>,
        args: &'a [Expr],
        env: &Env<'a>,
        k: Rc<Cont<'a>>,
        st: St,
    ) -> A {
        let calls = match self.known_calls(e.id(), c, args, env, &st) {
            Ok(calls) => calls,
            Err(h) => return self.halted(h),
        };
        let Some((last, others)) = calls.split_last() else {
            return unsupported("a call no arguments reach");
        };
        if others.is_empty() {
            return self.unfold_act(|s| s.act(last.body, &last.env, k, st));
        }
        // a constant definition assigns nothing, so all it does is let the path pass, once for
        // each way its disjunctions let it
        let probe = Rc::new(Cont::Found);
        let passes = self.grouped(&calls, |s, call| {
            let action = s.region(|s| {
                s.unfold_act(|s| s.act(call.body, &call.env, probe.clone(), st.clone()))
            });
            action.ok().and_then(|a| found(&a))
        });
        match passes {
            Ok(Some((tested, last))) => {
                let mut action = self.passed(last, &k, &st)?;
                for (cond, times) in tested.into_iter().rev() {
                    action = Action::If {
                        cond,
                        then: Box::new(self.passed(times, &k, &st)?),
                        els: Box::new(action),
                    };
                }
                return Ok(action);
            }
            Ok(None) => {}
            Err(h) => return self.halted(h),
        }
        let run = |s: &mut Self, call: &KnownCall<'a>| {
            s.region(|s| s.unfold_act(|s| s.act(call.body, &call.env, k.clone(), st.clone())))
        };
        let tests: Vec<_> = others.iter().map(|call| self.taken(call)).collect();
        let mut action = run(self, last)?;
        for (call, cond) in others.iter().zip(tests).rev() {
            action = Action::If {
                cond,
                then: Box::new(run(self, call)?),
                els: Box::new(action),
            };
        }
        Ok(action)
    }

    /// The rest of the path, `times` over
    fn passed(&mut self, times: usize, k: &Rc<Cont<'a>>, st: &St) -> A {
        let rest: Result<Vec<_>, _> = (0..times)
            .map(|_| self.region(|s| s.next_conj(k.clone(), st.clone())))
            .collect();
        Ok(choose(rest?))
    }

    fn next_conj(&mut self, k: Rc<Cont<'a>>, st: St) -> A {
        match &*k {
            Cont::Done => self.candidate(st),
            Cont::Found => Ok(Action::Found),
            Cont::Changed(v, env, rest) => {
                let changing = std::mem::replace(&mut self.changing, self.searching);
                let same = self.unchanged_value(v, env, &st);
                self.changing = changing;
                match same {
                    Ok(same) => {
                        let changed = self.not(same);
                        self.guarded(changed, rest.clone(), st)
                    }
                    Err(h) => self.halted(h),
                }
            }
            Cont::Then(e, env, rest) => self.act(e, env, rest.clone(), st),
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
            | Mode::Candidate
            | Mode::Step
            | Mode::Primed
            | Mode::Atom
            | Mode::Edge
            | Mode::Post => {
                return unsupported("action outside a state walk");
            }
        };
        // no step the search takes evaluates it, as where a conjunct before it always fails
        if !self.applications.demanded(e.id()) {
            return self.halted(Halt::Unreached(e.id()));
        }
        let entry = walk.entry(&st.primed, Option::is_some);
        let plan = self.applications.get(e.id(), entry)?;
        match plan {
            Application::Predicate | Application::Kept(_) => {
                return self.guard_value(e, env, k, st);
            }
            Application::Selected(selection) => {
                let (body, inner) = match self.selected(e, selection, env, &st) {
                    Ok(frame) => frame,
                    Err(h) => return self.halted(h),
                };
                return self.unfold_act(|s| s.act(body, &inner, k, st));
            }
            Application::EagerFunction(f, args) => {
                let result = self
                    .eager_function(f, args, env, &st, id)
                    .and_then(|v| self.boolean(v, "an action", id));
                return match result {
                    Ok(v) => self.guarded(v, k, st),
                    Err(h) => self.halted(h),
                };
            }
            Application::Walk => {}
            Application::LazyOperator(call) => {
                return match call {
                    OperatorCall::Global(op, args) => {
                        self.call_act(e, &Callable::Global(*op), args, env, k, st)
                    }
                    OperatorCall::Local(slot, args) => match lookup(env, *slot) {
                        Some((Bound::Let(def), at)) if def.params.is_empty() && args.is_empty() => {
                            if let Err(h) = self.no_let_effects(def) {
                                return self.halted(h);
                            }
                            self.unfold_act(|s| s.act(&def.body, &at, k, st))
                        }
                        Some((Bound::Let(def), at)) => {
                            self.call_act(e, &Callable::Let(def, at), args, env, k, st)
                        }
                        Some((Bound::Op(c), _)) => self.call_act(e, &c, args, env, k, st),
                        Some((Bound::Lazy(x, xenv), _)) if args.is_empty() => {
                            self.act(x, &xenv, k, st)
                        }
                        Some((Bound::Val(_), _)) if args.is_empty() => {
                            self.guard_value(e, env, k, st)
                        }
                        Some((Bound::Lazy(..) | Bound::Val(_), _)) | None => {
                            unsupported("an unresolved local action call")
                        }
                    },
                };
            }
            Application::Value
            | Application::LazyDomain(_)
            | Application::SelectSeq(..)
            | Application::EagerOperands(..) => {
                return unsupported("value without an action entry");
            }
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
                let c = match self.truth(c, env, &st, "an IF condition") {
                    Ok(c) => c,
                    Err(h) => return self.halted(h),
                };
                match static_bool(&c) {
                    Some(true) => self.act(a, env, k, st),
                    Some(false) => self.act(b, env, k, st),
                    None => {
                        let then = self.region(|s| s.act(a, env, k.clone(), st.clone()))?;
                        let els = self.region(|s| s.act(b, env, k, st))?;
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
                let c = match self.truth(a, env, &st, "an implication") {
                    Ok(c) => c,
                    Err(h) => return self.halted(h),
                };
                match static_bool(&c) {
                    Some(true) => self.act(b, env, k, st),
                    Some(false) => self.next_conj(k, st),
                    None => {
                        let then = self.region(|s| s.act(b, env, k.clone(), st.clone()))?;
                        let els = self.region(|s| s.next_conj(k, st))?;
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
                    if let Err(h) = self.no_let_effects(def) {
                        return self.halted(h);
                    }
                    self.unfold_act(|s| s.act(&def.body, &at, k, st))
                }
                Some((Bound::Let(_) | Bound::Op(_) | Bound::Val(_), _)) | None => {
                    self.guard_value(e, env, k, st)
                }
            },
            ExprKind::Eq(lhs, rhs) => match self.target(lhs, env, &st)? {
                Some(v) if st.primed[v.index()].is_none() => {
                    let x = match self.value(rhs, env, &st) {
                        Ok(x) => x,
                        Err(h) => return self.halted(h),
                    };
                    self.assign(v, x, k, st)
                }
                Some(_) | None => self.guard_value(e, env, k, st),
            },
            ExprKind::In(lhs, set) => match self.target(lhs, env, &st)? {
                Some(v) if st.primed[v.index()].is_none() => {
                    let s = match self.stream(set, env, &st) {
                        Ok(s) => s,
                        Err(h) => return self.halted(h),
                    };
                    self.assign_in(v, s, k, st)
                }
                Some(_) | None => self.guard_value(e, env, k, st),
            },
            ExprKind::Builtin(warpspec_sema::hir::BuiltinId::Subseteq, args) if args.len() == 2 => {
                // `x' \subseteq S` assigns `x'` each subset of S, as `x' \in SUBSET S`
                match self.target(&args[0], env, &st)? {
                    Some(v) if st.primed[v.index()].is_none() => {
                        let s = match self.subsets(&args[1], env, &st, id) {
                            Ok(s) => s,
                            Err(h) => return self.halted(h),
                        };
                        self.assign_in(v, s, k, st)
                    }
                    Some(_) | None => self.guard_value(e, env, k, st),
                }
            }
            ExprKind::App(..) => unsupported("application without a function proof"),
            ExprKind::Unchanged(x) => {
                let vars = match self.unchanged_vars(x, env) {
                    Ok(v) => v,
                    Err(h) => return self.halted(h),
                };
                self.unchanged(vars, k, st, e)
            }
            ExprKind::SquareAct(a, v) => {
                // `[A]_v` is `A \/ UNCHANGED v`
                let vars = match self.unchanged_vars(v, env) {
                    Ok(v) => v,
                    Err(h) => return self.halted(h),
                };
                let first = self.region(|s| s.act(a, env, k.clone(), st.clone()))?;
                let second = self.region(|s| s.unchanged(vars, k, st, e))?;
                Ok(Action::Choose(vec![first, second]))
            }
            ExprKind::AngleAct(a, v) => {
                self.act(a, env, Rc::new(Cont::Changed(v, env.clone(), k)), st)
            }
            ExprKind::Temporal(..) | ExprKind::Enabled(_) | ExprKind::Compose(..) => {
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
    fn target(
        &self,
        lhs: &'a Expr,
        env: &Env<'a>,
        st: &St,
    ) -> Result<Option<VarId>, DeclineReason> {
        self.target_at(lhs, env, st, 32)
    }

    fn target_at(
        &self,
        lhs: &'a Expr,
        env: &Env<'a>,
        st: &St,
        depth: usize,
    ) -> Result<Option<VarId>, DeclineReason> {
        let Some(next) = depth.checked_sub(1) else {
            return Err(DeclineReason::UnsupportedFeature {
                why: "assignment target alias chain exceeds specialization depth limit".into(),
            });
        };
        if !may_target_var(lhs) {
            return Ok(None);
        }
        match (&lhs.kind, st.mode) {
            (ExprKind::Primed(v), Mode::Next) | (ExprKind::Var(v), Mode::Init) => Ok(Some(*v)),
            (ExprKind::Prime(x), Mode::Next) => self.unprimed_var_at(x, env, next),
            (ExprKind::Label(x), _) => self.target_at(x, env, st, next),
            (ExprKind::Local(slot) | ExprKind::CallLocal(slot, _), _) => {
                match (lookup(env, *slot), &lhs.kind) {
                    (Some((Bound::Lazy(x, xenv), _)), _) => self.target_at(x, &xenv, st, next),
                    (Some((Bound::Let(def), at)), ExprKind::Local(_)) if def.params.is_empty() => {
                        self.target_at(&def.body, &at, st, next)
                    }
                    (Some((Bound::Let(def), at)), ExprKind::CallLocal(_, args))
                        if def.params.is_empty() && args.is_empty() =>
                    {
                        self.target_at(&def.body, &at, st, next)
                    }
                    _ => Ok(None),
                }
            }
            (ExprKind::Call(op, args), _) if args.is_empty() => {
                let def = &self.input.program.ops[*op];
                if def.params.is_empty() && !def.rec_fn {
                    self.target_at(&def.body, &None, st, next)
                } else {
                    Ok(None)
                }
            }
            _ => Ok(None),
        }
    }

    /// The variable an expression primed as a whole stands for (`P'` for `P == x`)
    fn unprimed_var_at(
        &self,
        x: &'a Expr,
        env: &Env<'a>,
        depth: usize,
    ) -> Result<Option<VarId>, DeclineReason> {
        let st = St {
            mode: Mode::Init,
            primed: Vec::new(),
        };
        self.target_at(x, env, &st, depth)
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
                None => {
                    let h = self.raise(
                        FaultCause::EvalError,
                        "Attempted to evaluate a CASE with no conditions true".into(),
                        Some(e.id()),
                    );
                    self.halted(h)
                }
            };
        };
        let c = match self.truth(p, env, &st, "a CASE guard") {
            Ok(c) => c,
            Err(h) => return self.halted(h),
        };
        match static_bool(&c) {
            Some(true) => self.act(x, env, k, st),
            Some(false) => self.act_case(rest, other, env, k, st, e),
            None => {
                let then = self.region(|s| s.act(x, env, k.clone(), st.clone()))?;
                let els = self.region(|s| s.act_case(rest, other, env, k, st, e))?;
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
                let then = self.region(|s| s.next_conj(k, st))?;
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
        match self.truth(e, env, &st, "an action") {
            Ok(v) => self.guarded(v, k, st),
            Err(h) => self.halted(h),
        }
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
                let mut alts = Vec::with_capacity(ms.len());
                for m in ms {
                    alts.push(
                        self.region(|sp| sp.assign(v, CoreVal::Static(m), k.clone(), st.clone()))?,
                    );
                }
                Ok(choose(alts))
            }
            Stream::Dynamic(set) => {
                let es = sorts::elem(&sorts::of(&set));
                let elem = self.b.fresh_temp(es.clone());
                let x = CoreVal::Dynamic(elem, es.clone());
                self.loops += 1;
                let body = self.region(|sp| sp.assign(v, x, k, st));
                self.loops -= 1;
                Ok(Action::ForEach {
                    plan: IterPlan {
                        bounds: vec![PlanBound {
                            elem,
                            sort: es,
                            domain: Domain::Set(set),
                        }],
                    },
                    body: Box::new(body?),
                })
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
        let sets = match self.bind_sets(binds, env, &st, id) {
            Ok(s) => s,
            Err(h) => return self.halted(h),
        };
        let contexts = match super::value::all_static(&sets) {
            Some(statics) => match self.contexts(&statics) {
                Ok(c) => Some(c),
                Err(h) => return self.halted(h),
            },
            None if binds.iter().any(|b| b.tuple) => {
                return unsupported("a tuple bound over a set known only at run time");
            }
            None => {
                let mixed = |s: &CoreVal| match s {
                    CoreVal::Dynamic(_, Sort::Set(e)) => matches!(**e, Sort::Variants(_)),
                    CoreVal::Dynamic(..) | CoreVal::Static(_) => false,
                };
                let limit = match sets.iter().any(mixed) {
                    true => super::MIXED_CONTEXTS,
                    false => super::STATE_CONTEXTS,
                };
                self.listed_contexts(&sets, limit)
            }
        };
        let Some(contexts) = contexts else {
            let (plan, benv) = self.plan(sets.into_iter().map(Domain::Set).collect(), env);
            self.loops += 1;
            let r = self.region(|s| s.act(body, &benv, k, st));
            self.loops -= 1;
            return Ok(Action::ForEach {
                plan,
                body: Box::new(r?),
            });
        };
        let mut alts = Vec::with_capacity(contexts.len());
        for ctx in contexts {
            alts.push(self.region(|s| {
                let held = s.holds_context(&sets, &ctx);
                let walk = |s: &mut Self| {
                    let frames = match s.bind_frames(binds, &ctx, id) {
                        Ok(f) => f,
                        Err(h) => return s.halted(h),
                    };
                    s.act(body, &push_frames(env, frames), k.clone(), st.clone())
                };
                match static_bool(&held) {
                    Some(true) => walk(s),
                    Some(false) => Ok(Action::Disabled),
                    None => Ok(Action::If {
                        cond: held,
                        then: Box::new(s.region(walk)?),
                        els: Box::new(Action::Disabled),
                    }),
                }
            })?);
        }
        Ok(choose(alts))
    }

    /// The contexts of `sets` in enumeration order where the layout lists the few members each
    /// may hold, at most `limit` of them
    pub(super) fn listed_contexts(
        &self,
        sets: &[CoreVal],
        limit: usize,
    ) -> Option<Vec<Vec<CanonValue>>> {
        let dims = (sets.iter())
            .map(|s| match s {
                CoreVal::Static(c) => ops::set_members(&Reader, c, "enumeration").ok(),
                CoreVal::Dynamic(..) => self.b.known_members(s).map(|m| &m[..]),
            })
            .collect::<Option<Vec<_>>>()?;
        let rows = ops::product_rows(dims, limit, "the contexts of a bound");
        Some(rows.ok()?.collect())
    }

    /// Whether each set known only at run time holds its member in the context `ctx`
    pub(super) fn holds_context(&mut self, sets: &[CoreVal], ctx: &[CanonValue]) -> CoreVal {
        let mut held = self.bool(true);
        for (set, x) in sets.iter().zip(ctx) {
            if matches!(set, CoreVal::Dynamic(..)) {
                let x = CoreVal::Static(x.clone());
                let member = CoreExpr::Binary(CoreBinOp::In, x, set.clone());
                let member = self.b.bind(member, Sort::Bool);
                held = match static_bool(&held) {
                    Some(_) => member,
                    None => self
                        .b
                        .bind(CoreExpr::Binary(CoreBinOp::And, held, member), Sort::Bool),
                };
            }
        }
        held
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
        let sets = match self.bind_sets(binds, env, &st, id) {
            Ok(s) => s,
            Err(h) => return self.halted(h),
        };
        let Some(statics) = super::value::all_static(&sets) else {
            return unsupported("a universal action over a set known only at run time");
        };
        let contexts = match self.contexts(&statics) {
            Ok(c) => c,
            Err(h) => return self.halted(h),
        };
        let mut envs = Vec::with_capacity(contexts.len());
        for ctx in &contexts {
            match self.bind_frames(binds, ctx, id) {
                Ok(frames) => envs.push(push_frames(env, frames)),
                Err(h) => return self.halted(h),
            }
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

    /// The variables `UNCHANGED x` names, through tuples and the definitions that name them
    fn unchanged_vars(&mut self, x: &'a Expr, env: &Env<'a>) -> R<Vec<VarId>> {
        match &x.kind {
            ExprKind::Var(v) => Ok(vec![*v]),
            ExprKind::Tuple(xs) => {
                let mut out = Vec::new();
                for y in xs {
                    out.extend(self.unchanged_vars(y, env)?);
                }
                Ok(out)
            }
            ExprKind::Label(y) => self.unchanged_vars(y, env),
            ExprKind::Call(op, args) if args.is_empty() => {
                let body = &self.input.program.ops[*op].body;
                self.unfold(|s| s.unchanged_vars(body, &None))
            }
            ExprKind::Local(slot) | ExprKind::CallLocal(slot, _) => match lookup(env, *slot) {
                Some((Bound::Lazy(y, yenv), _)) => self.unchanged_vars(y, &yenv),
                Some((Bound::Let(def), at)) if def.params.is_empty() => {
                    self.unfold(|s| s.unchanged_vars(&def.body, &at))
                }
                Some((Bound::Let(_) | Bound::Op(_) | Bound::Val(_), _)) | None => {
                    super::unsupported("UNCHANGED of an expression that is no tuple of variables")
                }
            },
            ExprKind::Lit(_)
            | ExprKind::Const(_)
            | ExprKind::EvalError(_)
            | ExprKind::Unsupported(_)
            | ExprKind::Primed(_)
            | ExprKind::Prime(_)
            | ExprKind::Fresh(_)
            | ExprKind::Call(..)
            | ExprKind::Lambda(_)
            | ExprKind::OpRef(_)
            | ExprKind::Builtin(..)
            | ExprKind::And(_)
            | ExprKind::Or(_)
            | ExprKind::Not(_)
            | ExprKind::Implies(..)
            | ExprKind::Equiv(..)
            | ExprKind::Eq(..)
            | ExprKind::Neq(..)
            | ExprKind::In(..)
            | ExprKind::NotIn(..)
            | ExprKind::If(..)
            | ExprKind::Case(..)
            | ExprKind::Let(..)
            | ExprKind::Quant(..)
            | ExprKind::Choose(..)
            | ExprKind::SetEnum(_)
            | ExprKind::SetFilter(..)
            | ExprKind::SetMap(..)
            | ExprKind::FuncCons(..)
            | ExprKind::FuncSet(..)
            | ExprKind::Record(_)
            | ExprKind::RecordSet(_)
            | ExprKind::Except(..)
            | ExprKind::App(..)
            | ExprKind::Field(..)
            | ExprKind::Product(_)
            | ExprKind::Unchanged(_)
            | ExprKind::SquareAct(..)
            | ExprKind::AngleAct(..)
            | ExprKind::Compose(..)
            | ExprKind::Enabled(_)
            | ExprKind::Temporal(..) => {
                super::unsupported("UNCHANGED of an expression that is no tuple of variables")
            }
        }
    }

    /// `UNCHANGED <<v, ...>>`: each `v' = v` in order
    fn unchanged(&mut self, vars: Vec<VarId>, k: Rc<Cont<'a>>, mut st: St, e: &'a Expr) -> A {
        if st.mode != Mode::Next {
            return unsupported("UNCHANGED outside Next");
        }
        let mut ok = self.bool(true);
        for v in vars {
            let sort = self.var_sort(v);
            let cur = self.b.bind(CoreExpr::ReadVar(v), sort);
            match st.primed[v.index()].clone() {
                None => st.primed[v.index()] = Some(cur),
                // a variable assigned earlier on the path compares its value with the
                // current one
                Some(x) => {
                    let eq = match self.eq(x, cur, Some(e.id())) {
                        Ok(eq) => eq,
                        Err(h) => return self.halted(h),
                    };
                    ok = self.connect(true, ok, eq);
                }
            }
        }
        self.guarded(ok, k, st)
    }

    /// The end of a path: an incomplete successor, or a complete one judged by CONSTRAINT and
    /// then ACTION_CONSTRAINT in order
    fn candidate(&mut self, st: St) -> A {
        self.charge(st.primed.len())?;
        if let Some(v) = st.primed.iter().position(Option::is_none) {
            let name = self.input.program.var_name(VarId::from_index(v)).to_owned();
            return match st.mode {
                Mode::Init => {
                    let h = self.raise(
                        FaultCause::EvalError,
                        format!("The variable {name} was not initialized by the initial predicate"),
                        None,
                    );
                    self.halted(h)
                }
                Mode::Next
                | Mode::State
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
        let judge = self.judge(&cs, &state);
        self.phase = before;
        Ok(Action::Generate(Generated::Complete {
            state,
            judge: judge?,
        }))
    }

    /// The constraints `cs` on the candidate `state`, in order: a false one prunes it with no
    /// later one evaluated
    fn judge(
        &mut self,
        cs: &[(&'a Expr, FaultStage, Mode)],
        state: &[CoreVal],
    ) -> Result<Judge, DeclineReason> {
        let Some(((c, stage, mode), rest)) = cs.split_first() else {
            return Ok(Judge::Keep);
        };
        let st = St {
            mode: *mode,
            primed: state.iter().cloned().map(Some).collect(),
        };
        self.b.open();
        let before = std::mem::replace(&mut self.stage, *stage);
        // a path that stops belongs to the constraint's stage, so its site is made in it
        let r = match self.truth(c, &None, &st, "a constraint") {
            Ok(v) => Ok(v),
            Err(h) => Err(self.fails(h)),
        };
        self.stage = before;
        let j = match r {
            Ok(v) => match static_bool(&v) {
                Some(true) => self.judge(rest, state),
                Some(false) => Ok(Judge::Prune),
                None => {
                    self.b.open();
                    let then = self.judge(rest, state);
                    let stmts = self.b.close();
                    then.map(|then| Judge::If {
                        cond: v,
                        then: Box::new(judge_prefix(stmts, then)),
                        els: Box::new(Judge::Prune),
                    })
                }
            },
            Err(f) => f.map(Fails::judge),
        };
        let stmts = self.b.close();
        j.map(|j| judge_prefix(stmts, j))
    }
}

/// Whether `lhs` may name a variable it assigns left of `=`, `\in` or `\subseteq`: a superset of
/// every form `Spec::target_at` resolves, so a caller that must not mistake an assignment for a
/// test reads this one owner
pub(super) fn may_target_var(lhs: &Expr) -> bool {
    match &lhs.kind {
        ExprKind::Var(_)
        | ExprKind::Primed(_)
        | ExprKind::Prime(_)
        | ExprKind::Fresh(_)
        | ExprKind::Label(_)
        | ExprKind::Local(_)
        | ExprKind::CallLocal(..)
        | ExprKind::Call(..)
        | ExprKind::Let(..) => true,
        ExprKind::Lit(_)
        | ExprKind::Const(_)
        | ExprKind::EvalError(_)
        | ExprKind::Unsupported(_)
        | ExprKind::Lambda(_)
        | ExprKind::OpRef(_)
        | ExprKind::Builtin(..)
        | ExprKind::And(_)
        | ExprKind::Or(_)
        | ExprKind::Not(_)
        | ExprKind::Implies(..)
        | ExprKind::Equiv(..)
        | ExprKind::Eq(..)
        | ExprKind::Neq(..)
        | ExprKind::In(..)
        | ExprKind::NotIn(..)
        | ExprKind::If(..)
        | ExprKind::Case(..)
        | ExprKind::Quant(..)
        | ExprKind::Choose(..)
        | ExprKind::SetEnum(_)
        | ExprKind::SetFilter(..)
        | ExprKind::SetMap(..)
        | ExprKind::FuncCons(..)
        | ExprKind::FuncSet(..)
        | ExprKind::Record(_)
        | ExprKind::RecordSet(_)
        | ExprKind::Except(..)
        | ExprKind::App(..)
        | ExprKind::Field(..)
        | ExprKind::Tuple(_)
        | ExprKind::Product(_)
        | ExprKind::Unchanged(_)
        | ExprKind::SquareAct(..)
        | ExprKind::AngleAct(..)
        | ExprKind::Compose(..)
        | ExprKind::Enabled(_)
        | ExprKind::Temporal(..) => false,
    }
}
