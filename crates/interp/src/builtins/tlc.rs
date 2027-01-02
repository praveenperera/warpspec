//! The `TLC` module's operators with an effect or a draw: what they print, the registers they
//! write, and the members they pick at random

use warpspec_abi::effect_gate::EffectEvent;
use warpspec_sema::hir::{BuiltinId, Expr};
use warpspec_sema::jvm::EnumerableRandom;
use warpspec_tlc_value::draw::DrawCall;
use warpspec_tlc_value::order::Order;
use warpspec_tlc_value::{RecordForm, fun_sorted};

use super::arg_error;
use crate::error::{Fault, R};
use crate::eval::{Ctx, Draws, Effects, Env, Machine, Queue, Register, Shared, Stage};
use crate::value::{self, Dom, Lazy, Value};

/// TLC's `Assert`, whose Java holds only on TRUE: any other value, a non-Boolean one included,
/// fails it
pub(super) fn assert(holds: &Value, message: &Value) -> R<Value> {
    if matches!(holds, Value::Bool(true)) {
        return Ok(Value::TRUE);
    }
    Err(Fault::Assert(format!(
        "The first argument of Assert evaluated to FALSE; the second argument was:\n{message}"
    )))
}

/// The refusal of `bi` outside startup, where each state would draw anew
fn nondeterministic(bi: BuiltinId) -> Fault {
    Fault::unsupported(format!(
        "{bi:?}, which TLC computes from the clock or randomness"
    ))
}

impl<'p> Machine<'p> {
    /// The text `Print` and `PrintT` give `x`
    pub(super) fn print_operand(&self, x: &Value) -> R<String> {
        let opaque = x.has_opaque_lazy();
        if opaque {
            let mut filter = false;
            value::visit_lazy_values(x, &mut |l| filter |= matches!(**l, Lazy::Filter(_)));
            if filter {
                return Err(Fault::unsupported(
                    "printing a lazy filter whose TLA+ text is not preserved",
                ));
            }
        }
        // tuple and record members are copied, but a set shares its members.
        // materializing a function while printing affects only the handle the copy holds
        x.with_print_copy(self.budget(), |x, b| match x.to_tla_string(b) {
            Err(Fault::Unsupported(_))
                if !opaque && !self.expired() && self.limits.memory.stopped().is_none() =>
            {
                Ok(x.to_string())
            }
            result => result,
        })
        .map_err(|f| self.leaves_method(f.wrapped()))
    }

    /// `TLCSet(key, v)`
    pub(super) fn tlc_set(&self, key: Value, v: Value) -> R<Value> {
        match key {
            // only the breadth-first checker has a queue to pause
            Value::Str(ref name) if name.as_str() == "pause" && self.prog.dfid.is_some() => {
                Ok(Value::TRUE)
            }
            Value::Str(ref name) if name.as_str() == "exit" => {
                if matches!(v, Value::Bool(true)) && !self.before_checker() {
                    // DFID inherits AbstractChecker.stop, which always raises
                    if self.prog.dfid.is_some() {
                        return Err(self.dfid_method_error("stop not implemented"));
                    }
                    if self.search.queue.get() == Queue::Absent {
                        return Err(Fault::unsupported(
                            "TLCSet(\"exit\", TRUE) outside breadth-first search",
                        ));
                    }
                    // ending the search is the run's own effect: a run with no
                    // effects refuses it, and a recorded one keeps it in its ledger
                    self.observe(EffectEvent::RegisterWrite)?;
                    self.search.queue.set(Queue::Finished);
                }
                Ok(Value::TRUE)
            }
            Value::Int(i) if i < 0 => Err(Fault::module(format!(
                "The first argument of TLCSet should be a nonnegative integer, but instead it is {i}"
            ))),
            // TLC sets the Java system property the key names, which TLCGet("-D...")
            // then reads, process-wide and across workers; the interpreter reads
            // only the properties the command line gives
            Value::Str(ref name) if name.as_str().starts_with("-D") => Err(Fault::unsupported(
                format!("TLCSet({key}, ..) of a Java system property"),
            )),
            // in Init, TLC's main thread sets every worker's register; here one search
            // stands for them all, as one worker that took every step
            k if let Some(r) = Register::of(&k) => {
                let rehearsed = self.effects() == Effects::Rehearsed;
                if rehearsed && matches!(r, Register::Named(_)) {
                    return Err(Fault::unsupported(
                        "TLCSet of a named register in compiled witness verification",
                    ));
                }
                // SpecProcessor computes definitions before a checker or simulator
                // exists. TLCSet skips a named write then, but a numeric write needs
                // the missing simulator and leaves the definition to run at each use
                if self.before_checker() {
                    return match r {
                        Register::Named(_) => Ok(Value::TRUE),
                        Register::Index(_) => Err(Fault::eval(
                            "TLCSet of a numeric register before the checker starts",
                        )),
                    };
                }
                self.require_register_worker()?;
                let v = v.normalized(self.budget())?;
                if !rehearsed {
                    self.observe(EffectEvent::RegisterWrite)?;
                }
                if let Register::Named(name) = &r {
                    self.note_named_write(&r, name, &v);
                }
                self.log_shared(|| Shared::Write(r.clone()));
                self.registers.values.borrow_mut().insert(r, v);
                self.registers
                    .writes
                    .set(self.registers.writes.get().wrapping_add(1));
                Ok(Value::TRUE)
            }
            v => Err(arg_error(
                "first",
                "TLCSet",
                "nonnegative integer or string",
                &v,
            )),
        }
    }

    /// `RandomElement(S)`. TLC draws anew each time it evaluates the call: once for what it
    /// computes at startup, which any draw stands for as TLC seeds at random, and for each
    /// state during the search, whose draws would make other states than TLC's
    pub(super) fn random_element(&self, args: &'p [Expr], env: &Env<'p>, cx: &Ctx) -> R<Value> {
        if self.stage.get() != Stage::Startup {
            return Err(nondeterministic(BuiltinId::RandomElement));
        }
        let s = self.eval(&args[0], env, cx)?;
        let mut stream = self.random.enumerable.get();
        if self.prog.seed.is_some() {
            match &s {
                Value::Set(_)
                    if s.members(self.budget())?
                        .iter()
                        .all(|x| matches!(x, Value::Int(_) | Value::Bool(_))) => {}
                Value::Lazy(l) if matches!(l.as_ref(), Lazy::Interval(..)) => {}
                _ => {
                    return Err(Fault::unsupported(
                        "seeded RandomElement requires TLC's enumeration order",
                    ));
                }
            }
        }
        let value = self.draw_random(&s, &mut stream)?;
        self.random.enumerable.set(stream);
        if self.prog.seed.is_none() {
            self.record_choice(Draws::Startup);
        }
        self.record_draw(DrawCall::RandomElement(&s), value)
    }

    /// `JavaTime`, read once for what TLC computes at startup
    pub(super) fn java_time(&self) -> R<Value> {
        if self.stage.get() == Stage::Startup {
            self.startup_clock()
        } else {
            Err(nondeterministic(BuiltinId::JavaTime))
        }
    }

    /// Draws a member of finite set `s` matching TLC's `RandomElement` domain representation:
    /// `SetOfFcnsValue` lists its domain keys (`Dom::for_random_element`), record and tuple sets
    /// draw component-wise, and other sets enumerate before drawing uniformly
    fn draw_random(&self, s: &Value, stream: &mut EnumerableRandom) -> R<Value> {
        let budget = self.budget();
        match s {
            Value::Set(_) => {
                let xs = s.members(budget)?;
                if xs.is_empty() {
                    return Err(Fault::unsupported("RandomElement of the empty set"));
                }
                Ok(xs[stream.index(xs.len())].clone())
            }
            Value::Lazy(l) => match l.as_ref() {
                Lazy::Interval(lo, hi) if hi >= lo => {
                    let n = i32::try_from(i128::from(*hi) - i128::from(*lo) + 1).map_err(|_| {
                        Fault::unsupported("RandomElement of an oversized interval")
                    })?;
                    Ok(Value::Int(lo + stream.index(n as usize) as i64))
                }
                Lazy::Interval(..) => Err(Fault::unsupported("RandomElement of the empty set")),
                Lazy::FunSet(d, c) => {
                    let dom = d.members_for_enum(budget)?;
                    let mut kv = budget.vec(dom.len())?;
                    for k in dom.iter() {
                        budget.tick()?;
                        kv.push((k.clone(), self.draw_random(c, stream)?));
                    }
                    fun_sorted(kv, Dom::for_random_element(), budget)
                }
                Lazy::RecSet(fs) => {
                    let mut rec = budget.vec(fs.len())?;
                    for (name, set) in fs.iter() {
                        budget.tick()?;
                        rec.push((name.clone(), self.draw_random(set, stream)?));
                    }
                    rec.sort_by(|a, b| a.0.cmp(&b.0));
                    Ok(Value::Rec(
                        budget.entries(rec, Order::Sorted)?,
                        RecordForm::Record,
                    ))
                }
                Lazy::Product(ss) => {
                    let mut out = budget.vec(ss.len())?;
                    for set in ss.iter() {
                        budget.tick()?;
                        out.push(self.draw_random(set, stream)?);
                    }
                    Ok(Value::tuple(budget.items(out)?))
                }
                _ => {
                    let xs = s.members_for_enum(budget)?;
                    if xs.is_empty() {
                        return Err(Fault::unsupported("RandomElement of the empty set"));
                    }
                    Ok(xs[stream.index(xs.len())].clone())
                }
            },
            _ => Err(Fault::unsupported(format!(
                "RandomElement of {s}, whose draw order is unknown"
            ))),
        }
    }
}
