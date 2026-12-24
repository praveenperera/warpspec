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
use warpspec_sema::evaluation::{AfterAssigned, Walk};
use warpspec_sema::hir::{Bind, Expr, ExprKind, VarId};
use warpspec_value::canon::CanonValue;

use super::env::{Bound, Callable, Env, let_frame, lookup};
use super::sets::Stream;
use super::value::static_domains;
use super::{
    Fails, Halt, MAX_UNROLL, Mode, R, Spec, St, judge_prefix, prefix, sorts, static_bool,
    too_large, unsupported,
};
use crate::pipeline::core_ir::{
    Action, Bound as PlanBound, CoreExpr, CoreVal, Domain, EffectPhase, Generated, IterPlan, Judge,
    Stmt, each_action_stmt,
};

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

impl<'a> Spec<'a> {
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
        let st = St {
            mode: Mode::Next,
            primed: vec![None; self.vars()],
        };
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
            Cont::Changed(v, env, rest) => {
                let changing = std::mem::replace(&mut self.changing, self.searching);
                let same = self.unchanged_value(v, env, &st);
                self.changing = changing;
                let changed = self.not(same?);
                self.guarded(changed, rest.clone(), st)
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
                    let x = self.value(rhs, env, &st)?;
                    self.assign(v, x, k, st)
                }
                Some(_) | None => self.guard_value(e, env, k, st),
            },
            ExprKind::In(lhs, set) => match self.target(lhs, env, &st)? {
                Some(v) if st.primed[v.index()].is_none() => {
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
                let vars = self.unchanged_vars(x, env)?;
                self.unchanged(vars, k, st, e)
            }
            ExprKind::SquareAct(a, v) => {
                // `[A]_v` is `A \/ UNCHANGED v`
                let vars = self.unchanged_vars(v, env)?;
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
    pub(super) fn target(&self, lhs: &'a Expr, env: &Env<'a>, st: &St) -> R<Option<VarId>> {
        let init = match st.mode {
            Mode::Init => true,
            Mode::Next => false,
            Mode::State
            | Mode::Candidate
            | Mode::Step
            | Mode::Primed
            | Mode::Atom
            | Mode::Edge
            | Mode::Post => return Ok(None),
        };
        match target(self.input, lhs, init, env) {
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
        match static_domains(&domains) {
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
        let sets = self.bind_sets(binds, env, &st, id)?;
        let Some(statics) = super::value::all_static(&sets) else {
            return unsupported("a universal action over a set known only at run time");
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
                    unsupported("UNCHANGED of an expression that is no tuple of variables")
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
                unsupported("UNCHANGED of an expression that is no tuple of variables")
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
            let cur = match self.fixed.get(&v) {
                Some(x) => CoreVal::Static(x.clone()),
                None => self.bind(CoreExpr::ReadVar(v), sort),
            };
            match st.primed[v.index()].clone() {
                None => st.primed[v.index()] = Some(cur),
                // a variable assigned earlier on the path compares its value with the
                // current one
                Some(x) => {
                    let eq = self.eq(x, cur, Some(e.id()))?;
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
                Mode::Init => self.fail(
                    FaultCause::EvalError,
                    format!("The variable {name} was not initialized by the initial predicate"),
                    None,
                ),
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
    fn judge(&mut self, cs: &[(&'a Expr, FaultStage, Mode)], state: &[CoreVal]) -> R<Judge> {
        let Some(((c, stage, mode), rest)) = cs.split_first() else {
            return Ok(Judge::Keep);
        };
        let st = St {
            mode: *mode,
            primed: state.iter().cloned().map(Some).collect(),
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
        let j = match r {
            Ok(v) => match static_bool(&v) {
                Some(true) => self.judge(rest, state),
                Some(false) => Ok(Judge::Prune),
                None => {
                    self.open();
                    let then = self.conditional(|s| s.judge(rest, state));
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
        let stmts = self.close();
        self.entries = entries;
        j.map(|j| judge_prefix(stmts, j))
    }
}
