//! Tail calls run as one loop
//!
//! Where nothing that is known ends a recursion, unfolding it stops at a depth. A definition
//! whose calls to itself are all the last thing it does needs none: one call gives the
//! arguments of the next, so a loop over the arguments runs the calls one after another. The
//! loop ends at the arguments the body calls itself no more for, and the body is evaluated for
//! them after it. TLC evaluates an argument where the body reads it, and the loop where the
//! call is, so an argument that fails in the loop stops the run without an answer. Where one
//! may fail, the first calls are unfolded, which raises their errors as TLC does, and a loop
//! runs the rest.

use std::cell::{Cell, RefCell};

use warpspec_lir::budget::NodeBudget;
use warpspec_sema::hir::{Expr, ExprId, ExprKind};

use super::deep::Call;
use super::entries::{Evaluated, HeldAs};
use super::env::{Bound, Env, Frame, lookup};
use super::sorts;
use super::value::Demand;
use super::{Fails, Halt, MAX_UNFOLD, Mode, R, Spec, St, growth, unsupported};
use crate::pipeline::analysis::TailCalls;
use crate::pipeline::core_ir::{CoreExpr, CoreVal, FoldSource, Sort};
use crate::pipeline::types::{SiteCause, TrapReason};

/// How many calls a loop runs. TLC's own stack ends a recursion long before
const MAX_CALLS: u32 = 1 << 20;

/// The nested calls from which a loop is tried for a body that calls itself once on a path, and
/// for one that does so twice, whose calls double at each level. The code of the unfolded calls
/// grows with the square of them, and may turn out too large when it is too late for a loop
const LOOP_RATHER: u32 = 32;
const LOOP_RATHER_TWICE: u32 = 7;

/// How many calls are unfolded before a loop runs the rest. Each that reads an argument writes
/// again what all calls around it gave to it, so the code grows with the square of them
fn unfolded_first(tail: TailCalls) -> usize {
    match tail.once {
        true => 32,
        // each level has twice the calls of the one around it
        false => 6,
    }
}

/// The recursion a loop can run that is unfolded first
pub(super) struct Unfolded {
    pub body: ExprId,
    /// As in [`TailCalls`]
    pub once: bool,
    /// How many times the body was entered
    pub calls: u32,
    /// The work done before the first of them
    pub from: NodeBudget,
    /// The nested calls a loop is tried before, where that many may be needed
    pub most: u32,
    /// Whether nothing known ends its calls
    pub open: bool,
}

/// The arguments a loop may carry, besides those that hold of any call
#[derive(Clone, Copy, PartialEq, Eq)]
enum Carries {
    /// None that may stop the run where the unfolded calls would not, as they still may be
    All,
    /// A sequence of no known length too, which has room for some elements only
    Sure,
    /// One that may fail as well, which stops the run
    Failing,
}

/// A recursion run as a loop
struct Loop<'c, 'a> {
    body: &'a Expr,
    frame: &'c Frame<'a>,
    /// The places of the arguments its calls change
    carried: Vec<usize>,
    carries: Carries,
    /// Whether an argument cannot be carried
    unfit: Cell<bool>,
    /// How TLC keeps each of them, as the calls read them
    kept: RefCell<Vec<HeldAs>>,
    /// The same of every one a call may give
    given: RefCell<Vec<HeldAs>>,
}

impl Loop<'_, '_> {
    /// Whether the calls read each argument as all of them give it
    fn settled(&self) -> bool {
        *self.kept.borrow() == *self.given.borrow()
    }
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
        let limits: &[u32] = match tail.once {
            true => &[LOOP_RATHER, MAX_UNFOLD],
            false => &[LOOP_RATHER_TWICE],
        };
        for &most in limits {
            // one that ends by what is known is unfolded, and its value keeps what is known
            let tried = Unfolded {
                body: call.body.id(),
                once: tail.once,
                calls: 0,
                from: self.budget,
                most,
                open: false,
            };
            let outer = self.unfolded.replace(tried);
            let value = self.undoable(
                |s| s.outermost(call, st, d),
                |s, _| s.unfolded.as_ref().is_some_and(|u| u.open),
            );
            self.unfolded = outer;
            if let Some(value) = value {
                return value.map(Some);
            }
            let kind = match most < MAX_UNFOLD && tail.once {
                true => Carries::All,
                false => Carries::Sure,
            };
            if let Some(value) = self.in_a_loop(call, tail, kind, st, d)? {
                return Ok(Some(value));
            }
        }
        Ok(None)
    }

    /// The value of `call`, which calls of the same body are around, where a loop runs it and
    /// the calls it leads to
    pub(super) fn rest_in_a_loop(
        &mut self,
        call: &Call<'a>,
        st: &St,
        d: Demand,
    ) -> R<Option<Evaluated>> {
        let id = call.body.id();
        let (Some(tail), false) = (
            call.plan.loops(),
            self.unfolded.as_ref().is_some_and(|u| u.body == id),
        ) else {
            return Ok(None);
        };
        if self.nested(id) != unfolded_first(tail) || self.loops(call, st, d)?.is_none() {
            return Ok(None);
        }
        self.in_a_loop(call, tail, Carries::Failing, st, d)
    }

    /// The value of `call` from a loop that `carries` its arguments. None where a loop cannot
    /// run it
    fn in_a_loop(
        &mut self,
        call: &Call<'a>,
        tail: TailCalls,
        carries: Carries,
        st: &St,
        d: Demand,
    ) -> R<Option<Evaluated>> {
        let Some(frame) = call.env.as_deref() else {
            return Ok(None);
        };
        let passed_on = |i: usize| i < 64 && tail.kept >> i & 1 == 1;
        let run = Loop {
            body: call.body,
            frame,
            carried: (0..frame.slots.len()).filter(|&i| !passed_on(i)).collect(),
            carries,
            unfit: Cell::new(false),
            kept: RefCell::default(),
            given: RefCell::default(),
        };
        // such calls never end
        if run.carried.is_empty() {
            return Ok(None);
        }
        loop {
            let value = self.undoable(
                |s| s.run_calls(&run, st, d),
                |_, value| {
                    !run.settled() || run.unfit.get() || matches!(value, Err(Halt::Decline(_)))
                },
            );
            if value.is_some() || run.unfit.get() || run.settled() {
                return value.transpose();
            }
            run.kept.replace(run.given.borrow().clone());
        }
    }

    /// The value the calls of `run` end with
    fn run_calls(&mut self, run: &Loop<'_, 'a>, st: &St, d: Demand) -> R<Evaluated> {
        let site = self.b.sites().len();
        let mut first = Vec::with_capacity(run.carried.len());
        for &i in &run.carried {
            first.push(self.carried_slot(run, &run.frame.slots[i], st)?);
        }
        if run.kept.borrow().is_empty() {
            run.kept.replace(first.iter().map(HeldAs::of).collect());
            run.given.replace(run.kept.borrow().clone());
        }
        let first = self.round(true, first.into_iter().map(|v| v.value).collect());
        let source = FoldSource::While { most: MAX_CALLS };
        let last = self.fold_steps(first.into(), source, Some(run.body.id()), |s, at| {
            let (env, args) = s.arguments(run, &at.value)?;
            s.unfold(|s| s.walk(run, run.body, &env, st, Walk::Step, &args))
        })?;
        let shape = self.shape(&last.value);
        let holds = !self.shapes.holds_open_run(shape)
            && self
                .b
                .top_stmts()
                .last()
                .is_some_and(growth::stays_in_range);
        let (env, args) = self.arguments(run, &last.value)?;
        let value = self.unfold(|s| s.walk(run, run.body, &env, st, Walk::Value(d), &args))?;
        if run.carries == Carries::All && !(holds && self.stops_as_calls_do(site)) {
            return unfit(run);
        }
        Ok(value)
    }

    /// Whether the loop written since the site `first` stops the run only after too many calls or
    /// at an integer out of range. The values of all its calls may take more forms together than
    /// those of each, which an operation on them may have no answer for
    fn stops_as_calls_do(&self, first: usize) -> bool {
        (self.b.sites()[first..].iter()).all(|site| match site.cause {
            SiteCause::Trap { reason, .. } => {
                reason == TrapReason::RecursionDepth || self.overflows.contains(&site.id)
            }
            _ => true,
        })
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
            let key = self.int(at + 2)?;
            let v = self.apply(held.clone(), key, None)?;
            slots[i] = Bound::Val(run.kept.borrow()[at].entries(v.clone()));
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
                    for (at, &i) in run.carried.iter().enumerate() {
                        let v = self.carried(run, &next[i], env, st)?;
                        let mut kept = run.given.borrow_mut();
                        kept[at] = kept[at].join(HeldAs::of(&v));
                        given.push(v.value);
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
    fn carried_slot(&mut self, run: &Loop<'_, 'a>, slot: &Bound<'a>, st: &St) -> R<Evaluated> {
        match slot {
            Bound::Val(v) => Ok(v.clone()),
            Bound::Lazy(arg) => {
                if matches!(st.mode, Mode::Init | Mode::Next) {
                    arg.read(self, st)?;
                }
                self.carried(run, arg.expr, &arg.env, st)
            }
            Bound::Op(_) | Bound::Let(_) => unfit(run),
        }
    }

    /// The value of the argument `e`, evaluated before the body may read it. Where it fails, or
    /// an integer is past its range, the run stops without an answer, as the body may never
    /// read it
    fn carried(&mut self, run: &Loop<'_, 'a>, e: &'a Expr, env: &Env<'a>, st: &St) -> R<Evaluated> {
        let first = self.b.sites().len();
        let v = self.raising(self.raising.entry(), |s| s.operand(e, env, st));
        match v {
            Ok(v)
                if run.carries == Carries::Failing && self.only_stops(first)
                    || self.only_overflows(first) =>
            {
                Ok(v)
            }
            Err(halt @ Halt::Halted(_)) => Err(halt),
            Ok(_) | Err(Halt::Fails(_) | Halt::Decline(_)) => unfit(run),
        }
    }
}

fn unfit<T>(run: &Loop<'_, '_>) -> R<T> {
    run.unfit.set(true);
    unsupported("an argument a loop cannot carry")
}
