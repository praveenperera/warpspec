//! Actions, walked in continuation-passing style: the conjuncts still to evaluate after a
//! branch point are specialized inside every branch, so each path knows statically which
//! primed variables it has assigned and with what
//!
//! The walk follows TLC's `getInitStates` and `getNextStates`: conjuncts left to right,
//! disjuncts as the branches of a [`CoreStmt::Fork`] in order, an existential over a set known
//! at compile time as one branch per binding in `ContextEnumerator` order (the first bound
//! varying fastest), and over a set known only at run time as nested [`CoreStmt::Loop`]s in the
//! same order. A path that reaches the end checks that it assigned every variable, prunes its
//! successor by each CONSTRAINT and then ACTION_CONSTRAINT in order, and emits it
//!
//! Each walk says how its paths end ([`Ended`]). A failing check under a condition known only
//! at run time ends only the paths that take it, so a later disjunct is still walked; only a
//! check that fails on every path stops the branches after it. A decline ends the whole walk

use std::rc::Rc;

use warpspec_abi::{FaultCause, FaultStage};
use warpspec_sema::hir::{Expr, ExprKind, VarId};

use super::env::{Bound, Callable, Env, let_frame, lookup, push};
use super::value::{members, nest_loops};
use super::{Halt, Mode, R, Spec, St, sorts};
use crate::pipeline::types::{CoreExpr, CoreStmt, CoreVal, DeclineReason};

/// How the paths of a walk from one point end
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Ended {
    /// No path stops at a failing check
    Complete,
    /// Some path may stop at a failing check, under a condition known only at run time; where
    /// it does not, the walk goes on to later branches
    ConditionalFault,
    /// Every path stops at a failing check, so no later branch runs
    UnconditionalFault,
}

impl Ended {
    /// The ends of a choice known only at run time between two walks
    fn either(self, other: Ended) -> Ended {
        match (self, other) {
            (Ended::UnconditionalFault, Ended::UnconditionalFault) => Ended::UnconditionalFault,
            (Ended::Complete, Ended::Complete) => Ended::Complete,
            _ => Ended::ConditionalFault,
        }
    }

    /// The ends of a walk run only where a condition known only at run time holds, or once
    /// per member of a set that may be empty
    fn guarded(self) -> Ended {
        match self {
            Ended::Complete => Ended::Complete,
            Ended::ConditionalFault | Ended::UnconditionalFault => Ended::ConditionalFault,
        }
    }

    /// The ends of two walks run one after the other, the second only where the first goes on
    fn then(self, next: Ended) -> Ended {
        match self {
            Ended::UnconditionalFault => Ended::UnconditionalFault,
            Ended::ConditionalFault => match next {
                Ended::UnconditionalFault => Ended::UnconditionalFault,
                _ => Ended::ConditionalFault,
            },
            Ended::Complete => next,
        }
    }
}

/// The outcome of walking an action: how its paths end, or why the check is declined
type A = Result<Ended, DeclineReason>;

/// The value a value walk gives, or the end of the path where that walk certainly faults
macro_rules! value {
    ($e:expr) => {
        match $e {
            Ok(v) => v,
            Err(Halt::Fault) => return Ok(Ended::UnconditionalFault),
            Err(Halt::Decline(d)) => return Err(d),
        }
    };
}

fn unsupported(why: &str) -> A {
    Err(DeclineReason::UnsupportedFeature { why: why.into() })
}

/// The conjuncts a path still has to evaluate, innermost first
enum Cont<'a> {
    Done,
    Then(&'a Expr, Env<'a>, Rc<Cont<'a>>),
}

impl<'a> Spec<'a> {
    /// Walks the action `e` from the root of a part of the model, its statements left in the
    /// builder's root scope
    pub(super) fn action_root(&mut self, e: &'a Expr, st: St) -> Result<(), DeclineReason> {
        self.act(e, &None, Rc::new(Cont::Done), st).map(|_| ())
    }

    fn next_conj(&mut self, k: Rc<Cont<'a>>, st: St) -> A {
        match &*k {
            Cont::Done => self.finish_path(st),
            Cont::Then(e, env, rest) => self.act(e, env, rest.clone(), st),
        }
    }

    /// An operator call's body walked as an action, one unfolding deeper
    fn unfold_act(&mut self, f: impl FnOnce(&mut Self) -> A) -> A {
        match self.unfold(|s| f(s).map_err(Halt::Decline)) {
            Ok(e) => Ok(e),
            Err(Halt::Decline(d)) => Err(d),
            Err(Halt::Fault) => Ok(Ended::UnconditionalFault),
        }
    }

    /// Specializes the action `e` in `env`, then the conjuncts of `k`, on the path `st`
    fn act(&mut self, e: &'a Expr, env: &Env<'a>, k: Rc<Cont<'a>>, st: St) -> A {
        let id = Some(e.id());
        match &e.kind {
            ExprKind::And(xs) => {
                let k = xs
                    .iter()
                    .rev()
                    .fold(k, |k, x| Rc::new(Cont::Then(x, env.clone(), k)));
                self.next_conj(k, st)
            }
            ExprKind::Or(xs) => {
                let branches: Vec<_> = xs.iter().map(|x| (x, env.clone())).collect();
                self.fork(branches, k, st)
            }
            ExprKind::Label(x) => self.act(x, env, k, st),
            ExprKind::Let(g, body) => {
                let env = let_frame(g, env);
                self.act(body, &env, k, st)
            }
            ExprKind::If(c, a, b) => {
                let c = value!(self.value(c, env, &st));
                let c = value!(self.boolean(c, "an IF condition", id));
                match self.static_bool(&c) {
                    Some(true) => self.act(a, env, k, st),
                    Some(false) => self.act(b, env, k, st),
                    None => {
                        let (then_branch, x) =
                            self.scoped(|s| s.act(a, env, k.clone(), st.clone()));
                        let x = x?;
                        let (else_branch, y) = self.scoped(|s| s.act(b, env, k, st));
                        let y = y?;
                        self.b.push(CoreStmt::If {
                            cond: c,
                            then_branch,
                            else_branch,
                        });
                        Ok(x.either(y))
                    }
                }
            }
            ExprKind::Case(arms, other) => self.act_case(arms, other.as_deref(), env, k, st, e),
            ExprKind::Quant(false, binds, body) => {
                let mut vals: Vec<CoreVal> = Vec::with_capacity(binds.len());
                for b in binds {
                    let v = match vals.last() {
                        Some(prev) if b.shares_set => prev.clone(),
                        _ => value!(self.value(&b.set, env, &st)),
                    };
                    vals.push(v);
                }
                match super::value::all_static(&vals) {
                    Some(statics) => {
                        let options = value!(self.bindings(binds, &statics, id));
                        let branches = options
                            .into_iter()
                            .map(|frames| {
                                (
                                    &**body,
                                    frames.into_iter().fold(env.clone(), |en, f| push(&en, f)),
                                )
                            })
                            .collect();
                        self.fork(branches, k, st)
                    }
                    None => self.exists_loop(binds, vals, body, env, k, st),
                }
            }
            ExprKind::Quant(true, binds, body) => {
                let mut vals = Vec::with_capacity(binds.len());
                for b in binds {
                    vals.push(value!(self.value(&b.set, env, &st)));
                }
                let Some(statics) = super::value::all_static(&vals) else {
                    return unsupported("a universal action over a set known only at run time");
                };
                let options = value!(self.bindings(binds, &statics, id));
                let k = options.into_iter().rev().fold(k, |k, frames| {
                    let benv = frames.into_iter().fold(env.clone(), |en, f| push(&en, f));
                    Rc::new(Cont::Then(body, benv, k))
                });
                self.next_conj(k, st)
            }
            ExprKind::Call(op, args) => {
                if args.is_empty()
                    && let Some(Some(_)) = self.input.startup.memos.get(op.index())
                {
                    // startup kept the definition's value, which TLC's lookup finds before
                    // the body
                    return self.guard_value(e, env, k, st);
                }
                let (body, fenv) = value!(self.call_frame(&Callable::Global(*op), args, env));
                self.unfold_act(|s| s.act(body, &fenv, k, st))
            }
            ExprKind::CallLocal(slot, args) => match lookup(env, *slot) {
                Some((Bound::Let(def), at)) if def.params.is_empty() && args.is_empty() => {
                    self.unfold_act(|s| s.act(&def.body, &at, k, st))
                }
                Some((Bound::Let(def), at)) => {
                    let (body, fenv) = value!(self.call_frame(&Callable::Let(def, at), args, env));
                    self.unfold_act(|s| s.act(body, &fenv, k, st))
                }
                Some((Bound::Op(c), _)) => {
                    let (body, fenv) = value!(self.call_frame(&c, args, env));
                    self.unfold_act(|s| s.act(body, &fenv, k, st))
                }
                Some((Bound::Lazy(x, xenv), _)) if args.is_empty() => self.act(x, &xenv, k, st),
                _ => self.guard_value(e, env, k, st),
            },
            ExprKind::Local(slot) => match lookup(env, *slot) {
                Some((Bound::Lazy(x, xenv), _)) => self.act(x, &xenv, k, st),
                Some((Bound::Let(def), at)) if def.params.is_empty() => {
                    self.unfold_act(|s| s.act(&def.body, &at, k, st))
                }
                _ => self.guard_value(e, env, k, st),
            },
            ExprKind::Eq(lhs, rhs) => match self.target(lhs, &st) {
                Some(v) if st.primed[v.index()].is_none() => {
                    let x = value!(self.value(rhs, env, &st));
                    self.assign(v, x, k, st)
                }
                _ => self.guard_value(e, env, k, st),
            },
            ExprKind::In(lhs, set) => match self.target(lhs, &st) {
                Some(v) if st.primed[v.index()].is_none() => {
                    let s = value!(self.value(set, env, &st));
                    self.assign_in(v, s, k, st, e)
                }
                _ => self.guard_value(e, env, k, st),
            },
            ExprKind::Unchanged(x) => {
                let vars = value!(self.unchanged_vars(x, env));
                self.unchanged(vars, k, st, e)
            }
            ExprKind::SquareAct(a, v) => {
                // `[A]_v` is `A \/ UNCHANGED v`
                let vars = value!(self.unchanged_vars(v, env));
                let (first, x) = self.scoped(|s| s.act(a, env, k.clone(), st.clone()));
                let x = x?;
                if x == Ended::UnconditionalFault {
                    self.b.push(CoreStmt::Fork {
                        branches: vec![first],
                    });
                    return Ok(x);
                }
                let (second, y) = self.scoped(|s| s.unchanged(vars, k, st, e));
                let y = y?;
                self.b.push(CoreStmt::Fork {
                    branches: vec![first, second],
                });
                Ok(x.then(y))
            }
            ExprKind::Temporal(..)
            | ExprKind::Enabled(_)
            | ExprKind::AngleAct(..)
            | ExprKind::Compose(..) => unsupported("a temporal or ENABLED form in an action"),
            _ => self.guard_value(e, env, k, st),
        }
    }

    /// The variable `lhs` assigns where it stands left of `=` or `\in`: `x'` in Next, `x` in
    /// Init
    fn target(&self, lhs: &Expr, st: &St) -> Option<VarId> {
        match (&lhs.kind, st.mode) {
            (ExprKind::Primed(v), Mode::Next) | (ExprKind::Var(v), Mode::Init) => Some(*v),
            (ExprKind::Label(x), _) => self.target(x, st),
            _ => None,
        }
    }

    /// One branch per `(action, env)`, each continuing with `k`, in order; a branch whose
    /// every path faults is the last, as TLC stops there
    fn fork(&mut self, branches: Vec<(&'a Expr, Env<'a>)>, k: Rc<Cont<'a>>, st: St) -> A {
        if let [(x, env)] = branches.as_slice() {
            return self.act(x, env, k, st);
        }
        let mut out = Vec::with_capacity(branches.len());
        let mut ended = Ended::Complete;
        for (x, env) in branches {
            let (stmts, r) = self.scoped(|s| s.act(x, &env, k.clone(), st.clone()));
            out.push(stmts);
            ended = ended.then(r?);
            if ended == Ended::UnconditionalFault {
                break;
            }
        }
        if !out.is_empty() {
            self.b.push(CoreStmt::Fork { branches: out });
        }
        Ok(ended)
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
                    let r: R<()> = self.fail(
                        FaultCause::EvalError,
                        "Attempted to evaluate a CASE with no conditions true".into(),
                        Some(e.id()),
                    );
                    value!(r);
                    Ok(Ended::UnconditionalFault)
                }
            };
        };
        let c = value!(self.value(p, env, &st));
        let c = value!(self.boolean(c, "a CASE guard", Some(p.id())));
        match self.static_bool(&c) {
            Some(true) => self.act(x, env, k, st),
            Some(false) => self.act_case(rest, other, env, k, st, e),
            None => {
                let (then_branch, a) = self.scoped(|s| s.act(x, env, k.clone(), st.clone()));
                let a = a?;
                let (else_branch, b) = self.scoped(|s| s.act_case(rest, other, env, k, st, e));
                let b = b?;
                self.b.push(CoreStmt::If {
                    cond: c,
                    then_branch,
                    else_branch,
                });
                Ok(a.either(b))
            }
        }
    }

    /// The rest of the path, run only where `ok` holds
    fn guarded(&mut self, ok: CoreVal, k: Rc<Cont<'a>>, st: St) -> A {
        match self.static_bool(&ok) {
            Some(true) => self.next_conj(k, st),
            Some(false) => Ok(Ended::Complete),
            None => {
                let (then_branch, r) = self.scoped(|s| s.next_conj(k, st));
                let r = r?;
                self.b.push(CoreStmt::If {
                    cond: ok,
                    then_branch,
                    else_branch: Vec::new(),
                });
                Ok(r.guarded())
            }
        }
    }

    /// An action that is a value: its Boolean guards the rest of the path
    fn guard_value(&mut self, e: &'a Expr, env: &Env<'a>, k: Rc<Cont<'a>>, st: St) -> A {
        let v = value!(self.value(e, env, &st));
        let v = value!(self.boolean(v, "an action", Some(e.id())));
        self.guarded(v, k, st)
    }

    fn assign(&mut self, v: VarId, x: CoreVal, k: Rc<Cont<'a>>, mut st: St) -> A {
        self.b.push(CoreStmt::AssignVar {
            var: v,
            value: x.clone(),
        });
        st.primed[v.index()] = Some(x);
        self.next_conj(k, st)
    }

    /// `x' \in S` for an unassigned `x'`: one branch per member, in TLC's order
    fn assign_in(&mut self, v: VarId, s: CoreVal, k: Rc<Cont<'a>>, st: St, e: &'a Expr) -> A {
        match &s {
            CoreVal::Static(set) => {
                let Some(ms) = members(set) else {
                    let r: R<()> = self.fail(
                        FaultCause::EvalError,
                        format!("{set} is not a set"),
                        Some(e.id()),
                    );
                    value!(r);
                    return Ok(Ended::UnconditionalFault);
                };
                if ms.len() == 1 {
                    return self.assign(v, CoreVal::Static(ms[0].clone()), k, st);
                }
                let mut out = Vec::with_capacity(ms.len());
                let mut ended = Ended::Complete;
                for m in ms {
                    let (stmts, r) =
                        self.scoped(|sp| sp.assign(v, CoreVal::Static(m), k.clone(), st.clone()));
                    out.push(stmts);
                    ended = ended.then(r?);
                    if ended == Ended::UnconditionalFault {
                        break;
                    }
                }
                if !out.is_empty() {
                    self.b.push(CoreStmt::Fork { branches: out });
                }
                Ok(ended)
            }
            CoreVal::Dynamic(_, sort) => {
                let elem = self.b.fresh_temp();
                let es = sorts::elem(sort);
                let x = CoreVal::Dynamic(elem, es.clone());
                let (body, r) = self.scoped(|sp| sp.assign(v, x, k, st));
                let r = r?;
                self.b.push(CoreStmt::Loop {
                    elem,
                    elem_sort: es,
                    domain: s,
                    body,
                });
                Ok(r.guarded())
            }
        }
    }

    /// `\E` over sets known only at run time: one loop per bound, the first innermost so it
    /// varies fastest
    fn exists_loop(
        &mut self,
        binds: &'a [warpspec_sema::hir::Bind],
        sets: Vec<CoreVal>,
        body: &'a Expr,
        env: &Env<'a>,
        k: Rc<Cont<'a>>,
        st: St,
    ) -> A {
        if binds.iter().any(|b| b.tuple) {
            return unsupported("a tuple bound over a set known only at run time");
        }
        let elems: Vec<_> = sets
            .iter()
            .map(|s| (self.b.fresh_temp(), sorts::elem(&sorts::of(s))))
            .collect();
        let benv = elems.iter().fold(env.clone(), |en, (t, s)| {
            push(&en, vec![Bound::Val(CoreVal::Dynamic(*t, s.clone()))])
        });
        let (stmts, r) = self.scoped(|sp| sp.act(body, &benv, k, st));
        let r = r?;
        for s in nest_loops(elems, sets, stmts) {
            self.b.push(s);
        }
        Ok(r.guarded())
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
                _ => super::unsupported("UNCHANGED of an expression that is no tuple of variables"),
            },
            _ => super::unsupported("UNCHANGED of an expression that is no tuple of variables"),
        }
    }

    /// `UNCHANGED <<v, ...>>`: each `v' = v` in order
    fn unchanged(&mut self, vars: Vec<VarId>, k: Rc<Cont<'a>>, mut st: St, e: &'a Expr) -> A {
        if st.mode != Mode::Next {
            return unsupported("UNCHANGED outside Next");
        }
        let mut pending: Vec<(VarId, CoreVal)> = Vec::new();
        for v in vars {
            let sort = self.var_sort(v);
            let cur = self.b.bind(CoreExpr::ReadVar(v), sort);
            match &st.primed[v.index()] {
                None => {
                    self.b.push(CoreStmt::AssignVar {
                        var: v,
                        value: cur.clone(),
                    });
                    st.primed[v.index()] = Some(cur);
                }
                Some(x) => pending.push((v, x.clone())),
            }
        }
        // a variable assigned earlier on the path compares its value with the current one
        let mut ok = self.bool(true);
        for (v, x) in pending {
            let sort = self.var_sort(v);
            let cur = self.b.bind(CoreExpr::ReadVar(v), sort);
            let eq = value!(self.eq(x, cur, Some(e.id())));
            ok = self.connect(true, ok, eq);
        }
        self.guarded(ok, k, st)
    }

    /// The end of a path: every variable assigned, then CONSTRAINT and ACTION_CONSTRAINT in
    /// order, then the successor
    fn finish_path(&mut self, st: St) -> A {
        if let Some(v) = st.primed.iter().position(Option::is_none) {
            let name = self.input.program.var_name(VarId::from_index(v)).to_owned();
            let what = match st.mode {
                Mode::Init => {
                    format!("The variable {name} was not initialized by the initial predicate")
                }
                _ => format!(
                    "Successor state is not completely specified by the next-state action: {name} is unassigned"
                ),
            };
            let r: R<()> = self.fail(FaultCause::EvalError, what, None);
            value!(r);
            return Ok(Ended::UnconditionalFault);
        }
        let plan = self.input.plan;
        let successor = St {
            mode: Mode::Successor,
            primed: st.primed.clone(),
        };
        for c in &plan.constraints {
            value!(self.prune(c, &successor, FaultStage::Constraint));
        }
        if st.mode == Mode::Next {
            let step = St {
                mode: Mode::Step,
                primed: st.primed.clone(),
            };
            for c in &plan.action_constraints {
                value!(self.prune(c, &step, FaultStage::ActionConstraint));
            }
        }
        self.b.push(CoreStmt::Emit { copies: None });
        Ok(Ended::Complete)
    }

    /// One constraint on the successor: a `Prune` the path's emission follows
    fn prune(&mut self, c: &'a Expr, st: &St, stage: FaultStage) -> R<()> {
        let before = std::mem::replace(&mut self.stage, stage);
        let r = self
            .value(c, &None, st)
            .and_then(|v| self.boolean(v, "a constraint", Some(c.id())));
        self.stage = before;
        let v = r?;
        self.b.push(CoreStmt::Prune { cond: v });
        Ok(())
    }
}
