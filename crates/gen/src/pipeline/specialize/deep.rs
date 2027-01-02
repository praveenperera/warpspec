//! Recursive calls that nest deeper than the compiler unfolds
//!
//! Each call unfolded nests the compiler's own, so only [`MAX_UNFOLD`] of them may. Three rules
//! make a deeper recursion shallow, and none lets one more call nest:
//!
//! - A call whose arguments are all known is evaluated in stages. Where it nests too deep, one
//!   of the calls it leads to is evaluated first, from the point the outer one starts at, and
//!   the outer one then ends where it reaches that value.
//! - A call whose shrinking argument is known only at run time and bounds no depth that may be
//!   unfolded, but has few values, is compiled once for each of them, with that value known.
//! - A call whose calls are all tail calls runs as a loop over its arguments (`tail.rs`).

use std::collections::HashMap;

use warpspec_abi::FaultStage;
use warpspec_sema::evaluation::FunctionTarget;
use warpspec_sema::hir::{Expr, ExprId, OpId};
use warpspec_value::canon::{CanonValue, Node};

use super::apply::Argument;
use super::entries::{Evaluated, LazyListings};
use super::env::{Bound, Env, FrameId};
use super::sites::Raising;
use super::value::Demand;
use super::{Fails, Halt, MAX_UNFOLD, Mode, R, Spec, St, static_bool};
use crate::pipeline::analysis::{ProvenShape, RecursionPlan, TailCalls};
use crate::pipeline::core_ir::{CoreVal, EffectPhase, FaultSite};
use crate::pipeline::types::TrapReason;

/// How many calls of a recursion may nest in all, evaluated in stages
const MAX_NESTED: u32 = 4096;

/// How many cases the values of a call's arguments may split it into
const MAX_CASES: usize = 256;

/// The body of a recursive definition and the frame of its arguments
#[derive(Clone)]
pub(super) struct Call<'a> {
    pub plan: RecursionPlan,
    pub body: &'a Expr,
    pub env: Env<'a>,
    /// Whether nothing but the arguments decides what it gives: the body reads no variable and
    /// has no effects
    pub constant: bool,
    /// Whether it defines an operator, not a function
    pub operator: bool,
}

/// The known values without parts that calls of definitions which read no variable gave, by
/// body and arguments. How such a value came about does not show, so it holds in any context
pub(super) type Calls = HashMap<(ExprId, Vec<CanonValue>), CanonValue>;

/// A call whose arguments are known values that TLC holds in one way only
#[derive(Clone)]
struct Known<'a> {
    plan: RecursionPlan,
    body: &'a Expr,
    /// The frames outside that of the arguments
    outer: Env<'a>,
    args: Vec<CanonValue>,
    demand: Demand,
    constant: bool,
}

impl Known<'_> {
    fn same(&self, other: &Self) -> bool {
        let outer = |k: &Self| -> Option<Option<FrameId>> {
            match &k.outer {
                None => Some(None),
                // a frame without an identity is never seen to be another
                Some(frame) => frame.id().map(Some),
            }
        };
        std::ptr::eq(self.body, other.body)
            && outer(self).is_some_and(|f| outer(other) == Some(f))
            && self.args == other.args
            && self.demand == other.demand
    }
}

/// What beside its arguments decides what a call gives
#[derive(Clone, Copy, PartialEq, Eq)]
struct Context {
    mode: Mode,
    target: FunctionTarget,
    raising: Raising,
    stage: FaultStage,
    phase: EffectPhase,
    in_method: bool,
    changing: bool,
    unlisted: bool,
}

/// What a call gives on every path
#[derive(Clone)]
enum Given {
    Value(Evaluated, LazyListings),
    /// TLC's error
    Fault(FaultSite),
}

/// The stages the outermost call of a recursion is evaluated in
pub(super) struct Stages<'a> {
    /// The context of the outermost call, which every call evaluated before it shares
    context: Context,
    /// The first call past this depth is the one evaluated first where the whole nests too deep.
    /// The levels before it are evaluated twice, so it is near the limit
    late: u32,
    /// That call
    next: Option<Known<'a>>,
    /// Whether a call since has nested too deep
    past: bool,
    /// The calls evaluated so far. Each was where the outermost call starts, so what it gives
    /// holds on every path inside that
    known: Vec<(Known<'a>, Given)>,
}

impl Stages<'_> {
    /// Notes that a call was not unfolded for its depth
    pub(super) fn nests_too_deep(&mut self) {
        self.past = true;
    }
}

impl<'a> Spec<'a> {
    /// Whether nothing but its arguments decides what a call of `op` gives
    pub(super) fn constant_call(&self, op: OpId) -> bool {
        let def = &self.input.program.ops[op];
        def.constant && !def.startup_reads_state && !self.facts.effects.op(op).any()
    }

    /// The value of the body of `call`
    pub(super) fn recursive_value(&mut self, call: &Call<'a>, st: &St, d: Demand) -> R<Evaluated> {
        let staged = matches!(d, Demand::Value | Demand::Truth(_));
        if !staged {
            return self.call_body(call, st, d);
        }
        let context = self.context(st);
        if let Some(stages) = &self.stages
            && stages.context == context
            && let Some(known) = self.known_call(call, st, d)?
        {
            return self.staged(known, st);
        }
        if self.unfolding(call.body.id()) {
            return match self.rest_in_a_loop(call, st, d)? {
                Some(value) => Ok(value),
                None => self.call_body(call, st, d),
            };
        }
        if let Some(tail) = self.loops(call, st, d)?
            && let Some(value) = self.tail_call(call, tail, st, d)?
        {
            return Ok(value);
        }
        if self.stages.is_none()
            && let Some((param, values)) = self.split(call, st)?
        {
            return self.case_of(call, param, &values, st, d);
        }
        self.outermost(call, st, d)
    }

    /// The calls of `call` a loop may run. What known arguments alone decide is found when the
    /// model is compiled, and so is that it has no end
    pub(super) fn loops(&mut self, call: &Call<'a>, st: &St, d: Demand) -> R<Option<TailCalls>> {
        let effects = self.facts.effects.at(call.body.id()).any();
        let Some(tail) = call.plan.loops().filter(|_| call.operator && !effects) else {
            return Ok(None);
        };
        let decided = call.constant && self.known_call(call, st, d)?.is_some();
        Ok((!decided).then_some(tail))
    }

    /// The value of `call`, which no call of the same body is around, unfolded
    pub(super) fn outermost(&mut self, call: &Call<'a>, st: &St, d: Demand) -> R<Evaluated> {
        if self.stages.is_some() {
            return self.call_body(call, st, d);
        }
        let Some(first) = self.known_call(call, st, d)? else {
            return self.call_body(call, st, d);
        };
        self.stages = Some(Stages {
            context: self.context(st),
            late: MAX_UNFOLD - MAX_UNFOLD.saturating_sub(self.depth) / 8,
            next: None,
            past: false,
            known: Vec::new(),
        });
        let value = self.in_stages(first, st);
        self.stages = None;
        value
    }

    fn context(&self, st: &St) -> Context {
        Context {
            mode: st.mode,
            target: self.target,
            raising: self.raising,
            stage: self.stage,
            phase: self.phase,
            in_method: self.in_method,
            changing: self.changing,
            unlisted: self.unlisted,
        }
    }

    fn call_body(&mut self, call: &Call<'a>, st: &St, d: Demand) -> R<Evaluated> {
        self.recurse(Some(call.plan), call.body, &call.env, st, |s, body, env| {
            s.evaluated(body, env, st, d)
        })
    }

    // A call evaluated in stages

    /// The value of `first`, the outermost call. What one attempt wrote before it
    /// nested too deep is taken back once the next can get further
    fn in_stages(&mut self, first: Known<'a>, st: &St) -> R<Evaluated> {
        loop {
            let mut settled = Ok(false);
            let value = self.undoable(
                |s| s.known_body(&first, st),
                |s, value| {
                    let (past, next) = s.deeper();
                    if let Some(next) = next
                        && matches!(value, Err(Halt::Decline(_)))
                        // a frame without an identity has no call that is seen to be another
                        && next.same(&next)
                        && !next.same(&first)
                    {
                        settled = s.settle(next, st);
                    }
                    let again = matches!(settled, Ok(true) | Err(_));
                    if past && !again {
                        s.has_no_end();
                    }
                    again
                },
            );
            match value {
                Some(value) => return value,
                None => settled.map(|_| ())?,
            }
        }
    }

    /// Whether the walk just made nested too deep, and the call to evaluate first if so
    fn deeper(&mut self) -> (bool, Option<Known<'a>>) {
        let Some(stages) = self.stages.as_mut() else {
            return (false, None);
        };
        let next = stages.next.take();
        let past = std::mem::take(&mut stages.past);
        (past, next.filter(|_| past))
    }

    /// Notes that nothing known ends a recursion unfolded here
    pub(super) fn has_no_end(&mut self) {
        if let Some(unfolded) = &mut self.unfolded {
            unfolded.open = true;
        }
    }

    /// Evaluates `call`, and first the calls it leads to where it nests too deep as well.
    /// False where what one of them gives is not known now, or they do not end
    fn settle(&mut self, call: Known<'a>, st: &St) -> R<bool> {
        let stage = (MAX_UNFOLD.saturating_sub(self.depth) * 7 / 8).max(1);
        let most = MAX_NESTED.div_ceil(stage);
        let mut waiting = vec![call];
        while let Some(call) = waiting.last().cloned() {
            let entries = std::mem::take(&mut self.entries);
            let given = self.trial(|s| {
                let (given, reads) = s.track_primed_reads(|s| {
                    let mark = s.b.mark();
                    Ok(match s.known_body(&call, st) {
                        Ok(value) => {
                            let known = matches!(value.value, CoreVal::Static(_))
                                && s.b.wrote_nothing(mark);
                            known.then_some(Given::Value(value, s.entries))
                        }
                        Err(Halt::Fails(Fails::Raise(site))) => {
                            s.b.only_raised(mark, site).cloned().map(Given::Fault)
                        }
                        Err(halt) => return Err(halt),
                    })
                });
                Ok(given?.filter(|_| reads.is_empty()))
            });
            self.entries = entries;
            let (_, deeper) = self.deeper();
            match given {
                Ok(Some(given)) => {
                    let stages = self.stages.as_mut().expect("a recursion in stages");
                    stages.known.push((call, given));
                    waiting.pop();
                }
                Err(Halt::Halted(h)) => return Err(Halt::Halted(h)),
                Ok(None) | Err(Halt::Fails(_)) => return Ok(false),
                Err(Halt::Decline(_)) => {
                    let Some(next) = deeper.filter(|next| !waiting.iter().any(|w| w.same(next)))
                    else {
                        return Ok(false);
                    };
                    if waiting.len() >= most as usize {
                        return Ok(false);
                    }
                    waiting.push(next);
                }
            }
        }
        Ok(true)
    }

    /// The value of `call`, as an earlier stage found it if one did. The first near the
    /// limit is noted
    fn staged(&mut self, call: Known<'a>, st: &St) -> R<Evaluated> {
        let stages = self.stages.as_mut().expect("a recursion in stages");
        if let Some((_, given)) = stages.known.iter().find(|(k, _)| k.same(&call)) {
            return match given.clone() {
                Given::Value(value, entries) => {
                    self.entries.join(entries);
                    Ok(value)
                }
                Given::Fault(fault) => {
                    let site = self.b.site(fault.cause, fault.label, fault.expr);
                    Err(Halt::Fails(Fails::Raise(site)))
                }
            };
        }
        if stages.next.is_none() && self.depth >= stages.late {
            stages.next = Some(call.clone());
        }
        self.known_body(&call, st)
    }

    /// The value of the body of `call`, whose arguments are bound to their values. Left unread,
    /// one that grows at each level would be evaluated from the first again
    fn known_body(&mut self, call: &Known<'a>, st: &St) -> R<Evaluated> {
        let args = call.args.iter().cloned().map(CoreVal::Static);
        let env = self.push_env(&call.outer, args.map(Bound::value).collect());
        let at = Call {
            plan: call.plan,
            body: call.body,
            env,
            constant: call.constant,
            operator: true,
        };
        if !call.constant {
            return self.call_body(&at, st, call.demand);
        }
        let key = (call.body.id(), call.args.clone());
        if let Some(value) = self.calls.get(&key).cloned().map(CoreVal::Static)
            // the error for a value of another kind names where the body computes it
            && (call.demand == Demand::Value || static_bool(&value).is_some())
        {
            self.charge(1)?;
            return Ok(value.into());
        }
        let mark = self.b.mark();
        let value = self.call_body(&at, st, call.demand)?;
        if let CoreVal::Static(v) = &value.value
            && scalar(v)
            && self.b.wrote_nothing(mark)
        {
            self.calls.insert(key, v.clone());
        }
        Ok(value)
    }

    /// `call` with its arguments, where every one of them is a known value that TLC holds in
    /// one way only, so that no more of it shows than the value
    fn known_call(&mut self, call: &Call<'a>, st: &St, demand: Demand) -> R<Option<Known<'a>>> {
        let Some(frame) = &call.env else {
            return Ok(None);
        };
        let frame = frame.clone();
        let args = self.try_fold(|s| {
            let mut args = Vec::with_capacity(frame.slots.len());
            for slot in &frame.slots {
                let v = match slot {
                    Bound::Val(v) => v.value.clone(),
                    Bound::Lazy(scoped) => s.value(scoped.expr, &scoped.env, st)?,
                    Bound::Op(_) | Bound::Let(_) => return Ok(None),
                };
                match v {
                    CoreVal::Static(v) if scalar(&v) => args.push(v),
                    CoreVal::Static(_) | CoreVal::Dynamic(..) => return Ok(None),
                }
            }
            Ok(Some(args))
        });
        let args = match args {
            Ok(args) => args,
            Err(Halt::Halted(h)) => return Err(Halt::Halted(h)),
            // the body meets what its argument fails or declines for, if it reads it
            Err(Halt::Fails(_) | Halt::Decline(_)) => None,
        };
        Ok(args.map(|args| Known {
            plan: call.plan,
            body: call.body,
            outer: frame.next.clone(),
            args,
            demand,
            constant: call.constant,
        }))
    }

    // A call split into cases

    /// The argument that the outermost `call` shrinks, with its values, where a case for each
    /// is compiled. None where the recursion is bounded without, or where they are too many
    fn split(&mut self, call: &Call<'a>, st: &St) -> R<Option<(usize, Vec<CanonValue>)>> {
        let slots = match &call.env {
            Some(frame) => frame.slots.clone(),
            None => return Ok(None),
        };
        let param = match call.plan {
            RecursionPlan::Shrinking { param, .. } => param,
            RecursionPlan::Loop(shape) => shape.param,
            RecursionPlan::General { .. } => return Ok(None),
        };
        let Some(slot) = slots.get(param) else {
            return Ok(None);
        };
        match self.argument(slot.clone(), call.plan, st)? {
            Argument::Known(_) | Argument::Stops => return Ok(None),
            Argument::Bounded(n) if n < MAX_UNFOLD => return Ok(None),
            Argument::Among(_) | Argument::Bounded(_) | Argument::Open => {}
        }
        let Some(shape) = self.total(slot.clone(), st)? else {
            return Ok(None);
        };
        let values = self.shapes.list(shape, MAX_CASES).unwrap_or_default();
        let few = !values.is_empty() && values.iter().all(scalar);
        Ok(few.then_some((param, values)))
    }

    /// What the argument `slot` may be, where evaluating it cannot fail, so that it may come
    /// before what the body evaluates first
    fn total(&mut self, slot: Bound<'a>, st: &St) -> R<Option<ProvenShape>> {
        let scoped = match slot {
            Bound::Val(v) => return Ok(Some(self.shape(&v.value))),
            Bound::Op(_) | Bound::Let(_) => return Ok(None),
            Bound::Lazy(scoped) => scoped,
        };
        let found = self.trial(|s| {
            let first = s.b.sites().len();
            let v = s.value(scoped.expr, &scoped.env, st)?;
            let total = s.only_overflows(first);
            Ok(total.then(|| s.shape(&v)))
        });
        match found {
            Err(Halt::Halted(h)) => Err(Halt::Halted(h)),
            Err(Halt::Fails(_) | Halt::Decline(_)) => Ok(None),
            Ok(shape) => Ok(shape),
        }
    }

    /// The value of `call` with its argument `param` tested against `values` in turn
    fn case_of(
        &mut self,
        call: &Call<'a>,
        param: usize,
        values: &[CanonValue],
        st: &St,
        d: Demand,
    ) -> R<Evaluated> {
        let frame = call.env.as_ref().expect("a frame of arguments").clone();
        let v = match &frame.slots[param] {
            Bound::Val(v) => v.value.clone(),
            Bound::Lazy(scoped) => self.value(scoped.expr, &scoped.env, st)?,
            Bound::Op(_) | Bound::Let(_) => unreachable!("an argument with values"),
        };
        self.cases(&v, values, &mut |s, value| {
            let mut slots = frame.slots.clone();
            slots[param] = Bound::value(CoreVal::Static(value.clone()));
            let env = s.push_env(&frame.next, slots);
            s.recursive_value(
                &Call {
                    env,
                    ..call.clone()
                },
                st,
                d,
            )
        })
    }

    /// What `f` gives for the one of `values` that `v` is
    fn cases(
        &mut self,
        v: &CoreVal,
        values: &[CanonValue],
        f: &mut dyn FnMut(&mut Self, &CanonValue) -> R<Evaluated>,
    ) -> R<Evaluated> {
        let Some((value, rest)) = values.split_first() else {
            let why = "an argument of a recursive call outside its inferred values";
            let site = self.trap(TrapReason::OutsideUniverse, why.into(), None);
            return Err(Halt::Fails(Fails::Raise(site)));
        };
        let here = self.eq(v.clone(), CoreVal::Static(value.clone()), None)?;
        // each case is an arm of its own: a walk of them all does not fit one closure's borrow
        let f = std::cell::RefCell::new(f);
        self.conditional_value(
            here,
            |s| (f.borrow_mut())(s, value),
            |s| s.cases(v, rest, &mut **f.borrow_mut()),
        )
    }
}

/// Whether `v` has no parts, so that TLC holds it in one way only
fn scalar(v: &CanonValue) -> bool {
    match v.node() {
        Node::Bool(_) | Node::Int(_) | Node::Str(_) | Node::Model(_) => true,
        Node::Set(_) | Node::Seq(_) | Node::Rec(_) | Node::Fun(_) => false,
    }
}
