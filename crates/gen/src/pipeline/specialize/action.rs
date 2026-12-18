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
//! Once a path has assigned every variable, Init tests what is left as a Boolean, as TLC's
//! `getInitStates` does. Next walks it on, as TLC does under `-nowarning`, but by default TLC
//! tests it as a Boolean too, and which one a run does is not part of the compiler's input: a
//! form the two read differently there (a disjunction, a quantifier, `[A]_v`) is declined

#![deny(clippy::wildcard_enum_match_arm)]

use std::rc::Rc;

use warpspec_abi::{FaultCause, FaultStage};
use warpspec_sema::hir::{Bind, Expr, ExprKind, VarId};

use super::env::{Bound, Callable, Env, let_frame, lookup};
use super::sets::{Stream, push_frames};
use super::{Halt, Mode, R, Spec, St, judge_prefix, prefix, sorts, static_bool};
use crate::pipeline::core_ir::{
    Action, Bound as PlanBound, CoreExpr, CoreVal, EffectPhase, Generated, IterPlan, Judge,
};
use crate::pipeline::types::DeclineReason;

/// The region a walk builds, or why the check is declined
type A = Result<Action, DeclineReason>;

fn unsupported(why: &str) -> A {
    Err(DeclineReason::UnsupportedFeature { why: why.into() })
}

/// The region a value walk that stopped ends its path with
fn halted(h: Halt) -> A {
    match h {
        Halt::Fails(f) => Ok(f.action()),
        Halt::Decline(d) => Err(d),
    }
}

/// One alternative, none, or a choice between several in order
pub(super) fn choose(mut alts: Vec<Action>) -> Action {
    match alts.len() {
        0 => Action::Disabled,
        1 => alts.pop().expect("one alternative"),
        _ => Action::Choose(alts),
    }
}

/// The conjuncts a path still has to evaluate, innermost first
enum Cont<'a> {
    Done,
    Then(&'a Expr, Env<'a>, Rc<Cont<'a>>),
}

/// Whether a walk stands where TLC splits Next into its actions at startup: through
/// disjunctions, labels, LETs, operator calls and existentials, before any conjunction
#[derive(Clone, Copy, PartialEq, Eq)]
enum Split {
    Startup,
    Inside,
}

impl<'a> Spec<'a> {
    /// Walks the action `e` from the root of Init (`next` false) or Next
    pub(super) fn action_root(&mut self, e: &'a Expr, st: St, next: bool) -> A {
        let split = if next { Split::Startup } else { Split::Inside };
        self.region(|s| s.act(e, &None, Rc::new(Cont::Done), st, split))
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
            Err(h) => halted(h),
        }
    }

    fn next_conj(&mut self, k: Rc<Cont<'a>>, st: St) -> A {
        if st.mode == Mode::Init && st.complete() {
            return self.test_rest(&k, st);
        }
        match &*k {
            Cont::Done => self.candidate(st),
            Cont::Then(e, env, rest) => self.act(e, env, rest.clone(), st, Split::Inside),
        }
    }

    /// Init with every variable assigned: each conjunct left is a Boolean that keeps the path
    /// or ends it, as TLC's `getInitStates` tests it
    fn test_rest(&mut self, k: &Rc<Cont<'a>>, st: St) -> A {
        match &**k {
            Cont::Done => self.candidate(st),
            Cont::Then(e, env, rest) => {
                let v = match self.truth(e, env, &st, "an initial predicate") {
                    Ok(v) => v,
                    Err(h) => return halted(h),
                };
                match static_bool(&v) {
                    Some(true) => self.test_rest(rest, st),
                    Some(false) => Ok(Action::Disabled),
                    None => {
                        let then = self.region(|s| s.test_rest(rest, st))?;
                        Ok(Action::If {
                            cond: v,
                            then: Box::new(then),
                            els: Box::new(Action::Disabled),
                        })
                    }
                }
            }
        }
    }

    /// Specializes the action `e` in `env`, then the conjuncts of `k`, on the path `st`
    fn act(&mut self, e: &'a Expr, env: &Env<'a>, k: Rc<Cont<'a>>, st: St, split: Split) -> A {
        let id = Some(e.id());
        if st.mode == Mode::Next && st.complete() && walks_apart(e) {
            return unsupported(
                "a disjunction, quantifier or [A]_v after every variable is assigned, which TLC \
                 walks under -nowarning and tests as a Boolean otherwise",
            );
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
                    alts.push(self.region(|s| s.act(x, env, k.clone(), st.clone(), split))?);
                }
                Ok(choose(alts))
            }
            ExprKind::Label(x) => self.act(x, env, k, st, split),
            ExprKind::Let(g, body) => {
                let env = let_frame(g, env);
                self.act(body, &env, k, st, split)
            }
            ExprKind::If(c, a, b) => {
                let c = match self.truth(c, env, &st, "an IF condition") {
                    Ok(c) => c,
                    Err(h) => return halted(h),
                };
                match static_bool(&c) {
                    Some(true) => self.act(a, env, k, st, Split::Inside),
                    Some(false) => self.act(b, env, k, st, Split::Inside),
                    None => {
                        let then =
                            self.region(|s| s.act(a, env, k.clone(), st.clone(), Split::Inside))?;
                        let els = self.region(|s| s.act(b, env, k, st, Split::Inside))?;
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
                    Err(h) => return halted(h),
                };
                match static_bool(&c) {
                    Some(true) => self.act(b, env, k, st, Split::Inside),
                    Some(false) => self.next_conj(k, st),
                    None => {
                        let then =
                            self.region(|s| s.act(b, env, k.clone(), st.clone(), Split::Inside))?;
                        let els = self.region(|s| s.next_conj(k, st))?;
                        Ok(Action::If {
                            cond: c,
                            then: Box::new(then),
                            els: Box::new(els),
                        })
                    }
                }
            }
            ExprKind::Quant(false, binds, body) => self.exists(binds, body, env, k, st, split, e),
            ExprKind::Quant(true, binds, body) => self.forall(binds, body, env, k, st, e),
            ExprKind::Call(op, args) => {
                if args.is_empty()
                    && let Some(Some(_)) = self.input.startup.memos.get(op.index())
                {
                    // startup kept the definition's value, which TLC's lookup finds before
                    // the body
                    return self.guard_value(e, env, k, st);
                }
                let (body, fenv) = match self.call_frame(&Callable::Global(*op), args, env) {
                    Ok(f) => f,
                    Err(h) => return halted(h),
                };
                self.unfold_act(|s| s.act(body, &fenv, k, st, split))
            }
            ExprKind::CallLocal(slot, args) => match lookup(env, *slot) {
                Some((Bound::Let(def), at)) if def.params.is_empty() && args.is_empty() => {
                    if let Err(h) = self.no_let_effects(def, &at) {
                        return halted(h);
                    }
                    self.unfold_act(|s| s.act(&def.body, &at, k, st, split))
                }
                Some((Bound::Let(def), at)) => {
                    let (body, fenv) = match self.call_frame(&Callable::Let(def, at), args, env) {
                        Ok(f) => f,
                        Err(h) => return halted(h),
                    };
                    self.unfold_act(|s| s.act(body, &fenv, k, st, split))
                }
                Some((Bound::Op(c), _)) => {
                    let (body, fenv) = match self.call_frame(&c, args, env) {
                        Ok(f) => f,
                        Err(h) => return halted(h),
                    };
                    self.unfold_act(|s| s.act(body, &fenv, k, st, split))
                }
                Some((Bound::Lazy(x, xenv), _)) if args.is_empty() => {
                    self.act(x, &xenv, k, st, split)
                }
                Some((Bound::Lazy(..) | Bound::Val(_), _)) | None => {
                    self.guard_value(e, env, k, st)
                }
            },
            ExprKind::Local(slot) => match lookup(env, *slot) {
                Some((Bound::Lazy(x, xenv), _)) => self.act(x, &xenv, k, st, split),
                Some((Bound::Let(def), at)) if def.params.is_empty() => {
                    if let Err(h) = self.no_let_effects(def, &at) {
                        return halted(h);
                    }
                    self.unfold_act(|s| s.act(&def.body, &at, k, st, split))
                }
                Some((Bound::Let(_) | Bound::Op(_) | Bound::Val(_), _)) | None => {
                    self.guard_value(e, env, k, st)
                }
            },
            ExprKind::Eq(lhs, rhs) => match self.target(lhs, env, &st)? {
                Some(v) if st.primed[v.index()].is_none() => {
                    let x = match self.value(rhs, env, &st) {
                        Ok(x) => x,
                        Err(h) => return halted(h),
                    };
                    self.assign(v, x, k, st)
                }
                Some(_) | None => self.guard_value(e, env, k, st),
            },
            ExprKind::In(lhs, set) => match self.target(lhs, env, &st)? {
                Some(v) if st.primed[v.index()].is_none() => {
                    let s = match self.stream(set, env, &st) {
                        Ok(s) => s,
                        Err(h) => return halted(h),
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
                            Err(h) => return halted(h),
                        };
                        self.assign_in(v, s, k, st)
                    }
                    Some(_) | None => self.guard_value(e, env, k, st),
                }
            }
            // TLC's Init never assigns through an applied function: it evaluates the
            // application as a value, which fails on a variable the body would assign
            ExprKind::App(f, args) => match st.mode {
                Mode::Init => self.guard_value(e, env, k, st),
                Mode::Next | Mode::State | Mode::Candidate | Mode::Step | Mode::Primed => {
                    self.act_apply(f, args, env, k, st, e)
                }
            },
            ExprKind::Unchanged(x) => {
                let vars = match self.unchanged_vars(x, env) {
                    Ok(v) => v,
                    Err(h) => return halted(h),
                };
                self.unchanged(vars, k, st, e)
            }
            ExprKind::SquareAct(a, v) => {
                // `[A]_v` is `A \/ UNCHANGED v`
                let vars = match self.unchanged_vars(v, env) {
                    Ok(v) => v,
                    Err(h) => return halted(h),
                };
                let first = self.region(|s| s.act(a, env, k.clone(), st.clone(), Split::Inside))?;
                let second = self.region(|s| s.unchanged(vars, k, st, e))?;
                Ok(Action::Choose(vec![first, second]))
            }
            ExprKind::Temporal(..)
            | ExprKind::Enabled(_)
            | ExprKind::AngleAct(..)
            | ExprKind::Compose(..) => unsupported("a temporal or ENABLED form in an action"),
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
            | ExprKind::Product(_) => self.guard_value(e, env, k, st),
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
                Some(o) => self.act(o, env, k, st, Split::Inside),
                None => halted(self.raise(
                    FaultCause::EvalError,
                    "Attempted to evaluate a CASE with no conditions true".into(),
                    Some(e.id()),
                )),
            };
        };
        let c = match self.truth(p, env, &st, "a CASE guard") {
            Ok(c) => c,
            Err(h) => return halted(h),
        };
        match static_bool(&c) {
            Some(true) => self.act(x, env, k, st, Split::Inside),
            Some(false) => self.act_case(rest, other, env, k, st, e),
            None => {
                let then = self.region(|s| s.act(x, env, k.clone(), st.clone(), Split::Inside))?;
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
            Err(h) => halted(h),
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
                            domain: set,
                        }],
                    },
                    body: Box::new(body?),
                })
            }
        }
    }

    /// `\E` in an action: each context of the bounds walks the body in TLC's order, its
    /// tuple bounds bound only as it is reached
    #[expect(clippy::too_many_arguments, reason = "one walk's whole position")]
    fn exists(
        &mut self,
        binds: &'a [Bind],
        body: &'a Expr,
        env: &Env<'a>,
        k: Rc<Cont<'a>>,
        st: St,
        split: Split,
        e: &'a Expr,
    ) -> A {
        let id = Some(e.id());
        // TLC evaluates the domain of an existential it splits Next at once, at startup
        if split == Split::Startup && binds.iter().any(|b| self.has_effects(&b.set, env)) {
            return Err(DeclineReason::UnsupportedEffect {
                op: None,
                why: "an existential whose domain has effects, which TLC evaluates once as it \
                      splits Next at startup"
                    .into(),
            });
        }
        let sets = match self.bind_sets(binds, env, &st, id) {
            Ok(s) => s,
            Err(Halt::Fails(_)) if split == Split::Startup => {
                return unsupported(
                    "an existential whose domain fails, which TLC reports as it splits Next at \
                     startup",
                );
            }
            Err(h) => return halted(h),
        };
        match super::value::all_static(&sets) {
            Some(statics) => {
                let contexts = match self.contexts(&statics) {
                    Ok(c) => c,
                    Err(h) => return halted(h),
                };
                let mut alts = Vec::with_capacity(contexts.len());
                for ctx in contexts {
                    alts.push(self.region(|s| {
                        let frames = match s.bind_frames(binds, &ctx, id) {
                            Ok(f) => f,
                            Err(h) => return halted(h),
                        };
                        let benv = push_frames(env, frames);
                        s.act(body, &benv, k.clone(), st.clone(), split)
                    })?);
                }
                Ok(choose(alts))
            }
            None => {
                if binds.iter().any(|b| b.tuple) {
                    return unsupported("a tuple bound over a set known only at run time");
                }
                let (plan, benv) = self.plan(binds, sets, env);
                self.loops += 1;
                let r = self.region(|s| s.act(body, &benv, k, st, split));
                self.loops -= 1;
                Ok(Action::ForEach {
                    plan,
                    body: Box::new(r?),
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
        let sets = match self.bind_sets(binds, env, &st, id) {
            Ok(s) => s,
            Err(h) => return halted(h),
        };
        let Some(statics) = super::value::all_static(&sets) else {
            return unsupported("a universal action over a set known only at run time");
        };
        let contexts = match self.contexts(&statics) {
            Ok(c) => c,
            Err(h) => return halted(h),
        };
        let mut envs = Vec::with_capacity(contexts.len());
        for ctx in &contexts {
            match self.bind_frames(binds, ctx, id) {
                Ok(frames) => envs.push(push_frames(env, frames)),
                Err(h) => return halted(h),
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

    /// `[i \in S |-> A][k]` as an action: TLC walks `A` with `i` bound to the key, after
    /// checking the key is in the domain
    fn act_apply(
        &mut self,
        f: &'a Expr,
        args: &'a [Expr],
        env: &Env<'a>,
        k: Rc<Cont<'a>>,
        st: St,
        e: &'a Expr,
    ) -> A {
        let Some((binds, body, fenv)) = self.lambda_of(f, env)? else {
            return self.guard_value(e, env, k, st);
        };
        let benv = match self.lambda_frames(binds, &fenv, args, env, &st, Some(e.id())) {
            Ok(b) => b,
            Err(h) => return halted(h),
        };
        self.act(body, &benv, k, st, Split::Inside)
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
                        Err(h) => return halted(h),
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
        if let Some(v) = st.primed.iter().position(Option::is_none) {
            let name = self.input.program.var_name(VarId::from_index(v)).to_owned();
            return match st.mode {
                Mode::Init => halted(self.raise(
                    FaultCause::EvalError,
                    format!("The variable {name} was not initialized by the initial predicate"),
                    None,
                )),
                Mode::Next | Mode::State | Mode::Candidate | Mode::Step | Mode::Primed => {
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
        let plan = self.input.plan;
        let mut cs: Vec<(&'a Expr, FaultStage, Mode)> = plan
            .constraints
            .iter()
            .map(|c| (c, FaultStage::Constraint, Mode::Candidate))
            .collect();
        let phase = match st.mode {
            Mode::Init => EffectPhase::InitCheck,
            Mode::Next | Mode::State | Mode::Candidate | Mode::Step | Mode::Primed => {
                cs.extend(
                    plan.action_constraints
                        .iter()
                        .map(|c| (c, FaultStage::ActionConstraint, Mode::Step)),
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
        let r = self.truth(c, &None, &st, "a constraint");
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
            Err(Halt::Fails(f)) => Ok(f.judge()),
            Err(Halt::Decline(d)) => Err(d),
        };
        let stmts = self.b.close();
        j.map(|j| judge_prefix(stmts, j))
    }
}

/// Whether TLC's two readings of what follows a complete assignment differ on `e`: walked as
/// an action it branches, tested as a Boolean it does not
fn walks_apart(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Or(xs) => xs.len() > 1,
        ExprKind::Quant(..) | ExprKind::SquareAct(..) => true,
        ExprKind::Lit(_)
        | ExprKind::Const(_)
        | ExprKind::EvalError(_)
        | ExprKind::Unsupported(_)
        | ExprKind::Local(_)
        | ExprKind::Label(_)
        | ExprKind::Var(_)
        | ExprKind::Primed(_)
        | ExprKind::Prime(_)
        | ExprKind::Fresh(_)
        | ExprKind::Call(..)
        | ExprKind::CallLocal(..)
        | ExprKind::Lambda(_)
        | ExprKind::OpRef(_)
        | ExprKind::Builtin(..)
        | ExprKind::And(_)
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
        | ExprKind::AngleAct(..)
        | ExprKind::Compose(..)
        | ExprKind::Enabled(_)
        | ExprKind::Temporal(..) => false,
    }
}
