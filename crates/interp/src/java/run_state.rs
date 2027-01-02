//! Operators that read what the run has made rather than its arguments alone: registers,
//! model values, the fingerprint function and the counterexample

use warpspec_sema::hir::JavaNative;
use warpspec_tlc_value::{RecordForm, tlc_ext::ValueFp64};

use super::Call;
use crate::cbor;
use crate::error::{Fault, R};
use crate::eval::{Ctx, Draws, Machine, Register, Shared, Stage};
use crate::value::{Dom, Value};

impl<'p> Machine<'p> {
    /// The value a [`super::Reach::Names`], [`super::Reach::Registers`] or
    /// [`super::Reach::State`] operator reads from the run in `cx`
    pub(super) fn read_run(&self, call: &Call<'_>, cx: &Ctx) -> R<Value> {
        match (call.op(), call.vals) {
            (JavaNative::FromCbor, [v]) => self.decode_cbor(v),
            (JavaNative::TlcModelValue, [Value::Str(m)]) => {
                let name = m.as_str();
                if self
                    .startup
                    .made_models
                    .borrow_mut()
                    .insert(name.to_string())
                {
                    self.startup
                        .made_models_order
                        .borrow_mut()
                        .push(name.to_string());
                }
                Ok(Value::Model(m.clone()))
            }
            (JavaNative::TlcModelValue, [v]) => Err(Value::module_fault(
                v,
                format!("TLCModelValue of a non-string {v}"),
            )),
            // a key that names no register, a negative index included, gives the default
            (JavaNative::TlcGetOrDefault, [k, default]) => {
                let Some(r) = Register::of(k) else {
                    return Ok(default.clone());
                };
                self.rehearses(&r, "TLCExt!TLCGetOrDefault")?;
                self.require_register_worker()?;
                self.log_shared(|| Shared::Read(Some(r.clone())));
                let registers = self.registers.values.borrow();
                Ok(registers.get(&r).unwrap_or(default).clone())
            }
            (JavaNative::TlcFp, [v]) => {
                let fp = self.value_fingerprint()?.fingerprint(v, call.budget)?;
                Ok(Value::Int(i64::from(fp as i32)))
            }
            (JavaNative::Trace, []) => self.trace(cx),
            (JavaNative::CounterExample, []) => self.counterexample(),
            (JavaNative::Counts, []) => self.possible_counts(),
            _ => Err(call.rejected()),
        }
    }

    /// TLC's fingerprint of a value under the run's polynomial. Where the command line names
    /// none, TLC picks one at random, so the run records that it chose
    pub(crate) fn value_fingerprint(&self) -> R<ValueFp64> {
        if self.prog.fp.is_none() {
            self.record_choice(Draws::Other);
        }
        ValueFp64::new(usize::from(self.prog.fp.unwrap_or(0)))
    }

    /// FromCBOR: the value a sequence of bytes encodes
    fn decode_cbor(&self, v: &Value) -> R<Value> {
        let not_bytes = || {
            Fault::eval(format!(
                "The argument of FromCBOR should be a sequence of integers in 0..255, but instead it is: {v}"
            ))
        };
        let Value::Seq(xs, _) = v else {
            return Err(not_bytes());
        };
        let bytes = xs
            .iter()
            .map(|x| match x {
                Value::Int(b) => u8::try_from(*b).map_err(|_| not_bytes()),
                _ => Err(not_bytes()),
            })
            .collect::<R<Vec<u8>>>()?;
        cbor::from_cbor(
            &bytes,
            &self.prog.interner,
            &|m| self.has_model(m),
            self.budget(),
        )
    }

    /// Whether model value `m` exists for CBOR's decoder: the cfg defines it or a
    /// `TLCModelValue` call made it
    pub(super) fn has_model(&self, m: &str) -> bool {
        self.prog.model_values.contains(m) || self.startup.made_models.borrow().contains(m)
    }

    /// `_Possible!_Counts`: mirrors `tlc2.module._Possible.counts`, normalizing each worker's
    /// `"s:_possible"` `FcnRcdValue` register and summing its integer entries across workers,
    /// stopping on non-integer entries, interval-backed functions, or 32-bit integer overflow
    fn possible_counts(&self) -> R<Value> {
        let budget = self.budget();
        if self.stage.get() == Stage::Startup {
            return Value::fun(Vec::new(), Dom::Listed, budget);
        }
        let workers = self.prog.tlc_workers.max(1);
        if self.context().in_search() && workers > 1 {
            return Err(Fault::unsupported(
                "_Possible!_Counts during search with multiple workers",
            ));
        }
        let atom = self.prog.interner.atom(crate::check::POSSIBLE_REGISTER);
        let key = Register::Named(atom.clone());
        let sources = self.named_register_copies(&key, &atom, false, "_Possible!_Counts")?;
        let mut totals: Vec<(Value, i32)> = Vec::new();
        let mut add = |k: Value, v: &Value, mult: u32| -> R<()> {
            let Value::Int(n) = v else {
                return Err(Fault::unsupported(
                    "_Possible!_Counts: non-integer entry in \"s:_possible\"",
                ));
            };
            let n32 = i32::try_from(*n)
                .ok()
                .and_then(|v| i32::try_from(mult).ok().and_then(|m| v.checked_mul(m)))
                .ok_or_else(|| Fault::unsupported("_Possible!_Counts integer overflow"))?;
            if let Some((_, entry)) = totals.iter_mut().find(|(existing, _)| existing == &k) {
                *entry = entry
                    .checked_add(n32)
                    .ok_or_else(|| Fault::unsupported("_Possible!_Counts integer overflow"))?;
            } else {
                totals.push((k, n32));
            }
            Ok(())
        };
        for (val, mult) in sources {
            match &val {
                Value::Fun(kv, Dom::Listed) => {
                    val.normalize_order_in(budget)?;
                    for (k, v) in kv.iter() {
                        add(k.clone(), v, mult)?;
                    }
                }
                Value::Rec(fs, RecordForm::Function) => {
                    val.normalize_order_in(budget)?;
                    for (k, v) in fs.iter() {
                        add(Value::Str(k.clone()), v, mult)?;
                    }
                }
                Value::Seq(xs, Dom::Listed) => {
                    val.normalize_order_in(budget)?;
                    for (idx, v) in xs.iter().enumerate() {
                        add(Value::Int(idx as i64 + 1), v, mult)?;
                    }
                }
                Value::Fun(_, Dom::Interval) | Value::Seq(_, Dom::Interval) => {
                    // `FcnRcdValue` with `intv != null` has `domain == null` in TLC's Java
                    return Err(Fault::unsupported(
                        "_Possible!_Counts: interval-backed function in \"s:_possible\"",
                    ));
                }
                // TLC's `_Possible.counts` inspects only `FcnRcdValue` entries and skips tuples,
                // records, unbuilt lambdas, and non-function values
                Value::Fun(_, Dom::Tuple | Dom::Unbuilt)
                | Value::Seq(_, Dom::Tuple | Dom::Unbuilt)
                | Value::Rec(_, RecordForm::Record)
                | Value::Bool(_)
                | Value::Int(_)
                | Value::Str(_)
                | Value::Model(_)
                | Value::Set(_)
                | Value::Lazy(_)
                | Value::LazyFun(_) => {}
                Value::Misread(read) => {
                    read.look();
                    return Err(Fault::unsupported(warpspec_tlc_value::order::MISREAD));
                }
            }
        }
        if totals.is_empty() {
            return Value::fun(Vec::new(), Dom::Listed, budget);
        }
        let entries: Vec<(Value, Value)> = totals
            .into_iter()
            .map(|(k, n)| (k, Value::Int(i64::from(n))))
            .collect();
        Value::fun(entries, Dom::Listed, budget)
    }
}
