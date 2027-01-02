//! Tail calls run as one loop
//!
//! Where nothing that is known ends a recursion, unfolding it stops at a depth. A definition
//! whose calls to itself are all the last thing it does needs none: one call gives the
//! arguments of the next, so a loop over the arguments runs the calls one after another. The
//! loop ends at the arguments the body calls itself no more for, and the body is evaluated for
//! them after it. TLC evaluates an argument where the body reads it, and the loop where the
//! call is, so only arguments that cannot fail, each a value without parts, are carried.

use std::cell::Cell;

use warpspec_sema::hir::{Expr, ExprId, ExprKind};

use super::deep::Call;
use super::entries::Evaluated;
use super::env::{Bound, Env, Frame, lookup};
use super::folds::is_scalar;
use super::sorts;
use super::value::Demand;
use super::{Fails, Halt, Mode, R, Spec, St, unsupported};
use crate::pipeline::analysis::TailCalls;
use crate::pipeline::core_ir::{CoreExpr, CoreVal, FoldSource, Sort};
use crate::pipeline::types::TrapReason;

/// How many calls a loop runs. TLC's own stack ends a recursion long before
const MAX_CALLS: u32 = 1 << 20;

/// The recursion a loop can run that is unfolded first
pub(super) struct Unfolded {
    pub body: ExprId,
    /// As in [`TailCalls`]
    pub once: bool,
    /// How many times the body was entered
    pub calls: u32,
    /// Whether nothing known ends its calls
    pub open: bool,
}

/// A recursion run as a loop
struct Loop<'c, 'a> {
    body: &'a Expr,
    frame: &'c Frame<'a>,
    /// The places of the arguments its calls change
    carried: Vec<usize>,
    /// Whether an argument cannot be carried
    unfit: Cell<bool>,
}

/// What the body of a recursion is walked for
#[derive(Clone, Copy)]
enum Walk {
    /// Whether it calls itself, and the arguments it does so with
    Step,
    /// Its value, where it calls itself no more
    Value(Demand),
}

impl<'a> Spec<'a> {
    /// The value of `call`, a recursion whose calls are its last act and which pass on the
    /// arguments `tail` tells. None where a loop cannot run it and nothing known ends it
    pub(super) fn tail_call(
        &mut self,
        call: &Call<'a>,
        tail: TailCalls,
        st: &St,
        d: Demand,
    ) -> R<Option<Evaluated>> {
        // one that ends by what is known is unfolded, and its value keeps what is known
        let tried = Unfolded {
            body: call.body.id(),
            once: tail.once,
            calls: 0,
            open: false,
        };
        let outer = self.unfolded.replace(tried);
        let value = self.attempt(
            |s| s.outermost(call, st, d),
            |s, _| s.unfolded.as_ref().is_some_and(|u| u.open),
        );
        self.unfolded = outer;
        if let Some(value) = value {
            return value.map(Some);
        }
        let Some(frame) = call.env.as_deref() else {
            return Ok(None);
        };
        let passed_on = |i: usize| i < 64 && tail.kept >> i & 1 == 1;
        let run = Loop {
            body: call.body,
            frame,
            carried: (0..frame.slots.len()).filter(|&i| !passed_on(i)).collect(),
            unfit: Cell::new(false),
        };
        // such calls never end
        if run.carried.is_empty() {
            return Ok(None);
        }
        let value = self.attempt(
            |s| s.run_calls(&run, st, d),
            |_, value| run.unfit.get() || matches!(value, Err(Halt::Decline(_))),
        );
        value.transpose()
    }

    /// The value the calls of `run` end with
    fn run_calls(&mut self, run: &Loop<'_, 'a>, st: &St, d: Demand) -> R<Evaluated> {
        let mut first = Vec::with_capacity(run.carried.len());
        for &i in &run.carried {
            first.push(self.carried_slot(run, &run.frame.slots[i], st)?);
        }
        let first = self.round(true, first);
        let source = FoldSource::While { most: MAX_CALLS };
        let last = self.fold_steps(first.into(), source, Some(run.body.id()), |s, at| {
            let (env, args) = s.arguments(run, &at.value)?;
            s.unfold(|s| s.walk(run, run.body, &env, st, Walk::Step, &args))
        })?;
        let (env, args) = self.arguments(run, &last.value)?;
        self.unfold(|s| s.walk(run, run.body, &env, st, Walk::Value(d), &args))
    }

    /// What the loop holds: whether the body is entered again, and the arguments it carries
    fn round(&mut self, again: bool, mut args: Vec<CoreVal>) -> CoreVal {
        args.insert(0, CoreVal::Static(self.tree.bool(again)));
        let sorts = args.iter().map(sorts::of).collect();
        self.bind(CoreExpr::MakeSeq(args), Sort::Tuple(sorts))
    }

    /// The frame of the arguments in `held`, and the ones the loop carries
    fn arguments(&mut self, run: &Loop<'_, 'a>, held: &CoreVal) -> R<(Env<'a>, Vec<CoreVal>)> {
        let mut slots = run.frame.slots.clone();
        let mut args = Vec::with_capacity(run.carried.len());
        for (at, &i) in run.carried.iter().enumerate() {
            let at = self.int(at + 2)?;
            let v = self.apply(held.clone(), at, None)?;
            slots[i] = Bound::value(v.clone());
            args.push(v);
        }
        Ok((self.push_env(&run.frame.next, slots), args))
    }

    /// `e`, the rest of the body of `run` entered with the carried arguments `args`
    fn walk(
        &mut self,
        run: &Loop<'_, 'a>,
        e: &'a Expr,
        env: &Env<'a>,
        st: &St,
        walk: Walk,
        args: &[CoreVal],
    ) -> R<Evaluated> {
        self.charge(1)?;
        match &e.kind {
            ExprKind::Label(x) => self.walk(run, x, env, st, walk, args),
            ExprKind::Let(g, body) => {
                let env = self.let_env(g, env);
                self.walk(run, body, &env, st, walk, args)
            }
            ExprKind::If(c, a, b) => self.if_by(c, [a, b], env, st, &|s, x| {
                s.walk(run, x, env, st, walk, args)
            }),
            ExprKind::Case(arms, other) => {
                self.case_by(arms, other.as_deref(), env, st, e, &|s, x| {
                    s.walk(run, x, env, st, walk, args)
                })
            }
            _ => match (self.calls_itself(run.body, e, env), walk) {
                (Some(next), Walk::Step) => {
                    let mut given = Vec::with_capacity(run.carried.len());
                    for &i in &run.carried {
                        given.push(self.carried(run, &next[i], env, st)?);
                    }
                    Ok(self.round(true, given).into())
                }
                (None, Walk::Step) => Ok(self.round(false, args.to_vec()).into()),
                (None, Walk::Value(d)) => self.evaluated(e, env, st, d),
                // the loop gave up before the calls ended
                (Some(_), Walk::Value(_)) => {
                    let why = format!("a recursion of more than {MAX_CALLS} calls");
                    let site = self.trap(TrapReason::RecursionDepth, why, Some(e.id()));
                    Err(Halt::Fails(Fails::Raise(site)))
                }
            },
        }
    }

    /// The arguments of `e` where it calls the operator whose body is `body`
    fn calls_itself(&self, body: &Expr, e: &'a Expr, env: &Env<'a>) -> Option<&'a [Expr]> {
        match &e.kind {
            ExprKind::Call(op, args) => {
                std::ptr::eq(body, &self.input.program.ops[*op].body).then_some(args)
            }
            ExprKind::CallLocal(slot, args) => match lookup(env, *slot)? {
                (Bound::Let(def), _) => std::ptr::eq(body, &def.body).then_some(args),
                (Bound::Val(_) | Bound::Lazy(_) | Bound::Op(_), _) => None,
            },
            _ => None,
        }
    }

    /// The value of the argument in `slot`, that the loop starts with
    fn carried_slot(&mut self, run: &Loop<'_, 'a>, slot: &Bound<'a>, st: &St) -> R<CoreVal> {
        match slot {
            Bound::Val(v) if is_scalar(&v.value) => Ok(v.value.clone()),
            Bound::Lazy(arg) => {
                if matches!(st.mode, Mode::Init | Mode::Next) {
                    arg.read(self, st)?;
                }
                self.carried(run, arg.expr, &arg.env, st)
            }
            Bound::Val(_) | Bound::Op(_) | Bound::Let(_) => unfit(run),
        }
    }

    /// The value of the argument `e`, evaluated before the body may read it. An integer past
    /// its range stops the run without an answer, as the body may never read it
    fn carried(&mut self, run: &Loop<'_, 'a>, e: &'a Expr, env: &Env<'a>, st: &St) -> R<CoreVal> {
        let first = self.b.sites().len();
        let v = self.raising(self.raising.entry(), |s| s.value(e, env, st));
        match v {
            Ok(v) if is_scalar(&v) && self.only_overflows(first) => Ok(v),
            Err(halt @ Halt::Halted(_)) => Err(halt),
            Ok(_) | Err(Halt::Fails(_) | Halt::Decline(_)) => unfit(run),
        }
    }
}

fn unfit<T>(run: &Loop<'_, '_>) -> R<T> {
    run.unfit.set(true);
    unsupported("an argument a loop cannot carry")
}
