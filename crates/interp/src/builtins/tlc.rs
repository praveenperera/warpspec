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
        self.text_of(x, |x| self.printed(x))
    }

    fn printed(&self, x: &Value) -> R<String> {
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
                self.rehearses(&r, "TLCSet")?;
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
                if self.effects() != Effects::Rehearsed {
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
    /// state during the search, whose draws would make other states than TLC's. A set it cannot
    /// draw from fails whatever it would draw, so the search raises that error
    pub(super) fn random_element(&self, args: &'p [Expr], env: &Env<'p>, cx: &Ctx) -> R<Value> {
        let s = self.eval(&args[0], env, cx)?;
        let mut stream = self.random.enumerable.get();
        if self.stage.get() != Stage::Startup {
            self.draw_random(&s, &mut stream)?;
            return Err(nondeterministic(BuiltinId::RandomElement));
        }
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

    /// Draws a member of finite set `s` as TLC's `RandomElement` does: a function for each key of
    /// its domain in turn, a record or tuple part by part, and any other set by its index
    /// in TLC's order. The Java method raises each error, whatever source the set holds
    fn draw_random(&self, s: &Value, stream: &mut EnumerableRandom) -> R<Value> {
        self.draw_member(s, stream).map_err(|fault| match fault {
            Fault::Eval(m) | Fault::Sourced(m) => Fault::Method(m),
            other => other,
        })
    }

    fn draw_member(&self, s: &Value, stream: &mut EnumerableRandom) -> R<Value> {
        let budget = self.budget();
        let listed = |stream: &mut EnumerableRandom| {
            let xs = s.set_enum(budget)?;
            let n = nonempty(xs.len() as u64)?;
            Ok(xs[stream.index(n) as usize].clone())
        };
        let Value::Lazy(l) = s else {
            if !s.is_set() {
                return Err(Fault::module(format!(
                    "Applying RandomElement to the following value,\nwhich is not a finite set:\n{s}"
                )));
            }
            return listed(stream);
        };
        match l.as_ref() {
            Lazy::Interval(lo, hi) => {
                // `IntervalValue.randomElement` draws by `size()` without listing the members
                value::check_interval_size(*lo, *hi, budget)?;
                let n = match hi >= lo {
                    true => hi.abs_diff(*lo).saturating_add(1),
                    false => 0,
                };
                let offset = stream.index(nonempty(n)?);
                Ok(Value::Int(lo.saturating_add_unsigned(offset)))
            }
            Lazy::Subset(base) => {
                let n = value::listing_size(s, budget)?;
                let base = base.set_enum(budget)?;
                Ok(value::subset_at(&base, u128::from(stream.index(n))))
            }
            Lazy::FunSet(d, c) => {
                let dom = d.set_enum(budget)?;
                let mut kv = budget.vec(dom.len())?;
                for k in dom.iter() {
                    budget.tick()?;
                    kv.push((k.clone(), self.draw_member(c, stream)?));
                }
                fun_sorted(kv, Dom::for_random_element(), budget)
            }
            Lazy::RecSet(fs) => {
                let mut rec = budget.vec(fs.len())?;
                for (name, set) in fs.iter() {
                    budget.tick()?;
                    rec.push((name.clone(), self.draw_member(set, stream)?));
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
                    out.push(self.draw_member(set, stream)?);
                }
                Ok(Value::tuple(budget.items(out)?))
            }
            _ => listed(stream),
        }
    }
}

/// The size `n` of a set to draw from, which TLC fails to draw from when it is empty
fn nonempty(n: u64) -> R<u64> {
    match n {
        0 => Err(Fault::eval(
            "Attempted to draw a random element of the empty set.",
        )),
        n => Ok(n),
    }
}
