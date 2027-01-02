//! `Integers` and `Naturals`: each operator's Java signature, the casts it makes of its
//! operands, and the comparisons that take any value and raise a module error

use warpspec_sema::IntegerPolicy;

use super::in_module;
use crate::error::{Fault, R};
use crate::eval::Machine;
use crate::value::{Lazy, Value};

impl Machine<'_> {
    /// `compute` of two operands that `Integers.method` takes as `IntValue`s
    pub(super) fn arithmetic(
        &self,
        method: &str,
        operands: (Value, Value),
        compute: impl FnOnce(IntegerPolicy, i64, i64) -> R<i64>,
    ) -> R<Value> {
        // TLC's `MethodValue` refuses the cast before any value's method runs
        let (a, b) =
            cast_both("IntValue", method, &operands).inspect_err(|f| self.raised_here(f))?;
        compute(self.prog.integers, a, b).map(Value::Int)
    }

    pub(super) fn negated(&self, v: &Value) -> R<Value> {
        let n = cast_int(v, || int_method("IntValue", "Neg", 1))
            .inspect_err(|f| self.raised_here(f))?;
        self.prog.integers.negate(n).map(Value::Int)
    }
}

/// Whether two integers compare as `holds` says. `<` and its kin take any values and raise a
/// module `EvalException` on others
pub(super) fn compare((a, b): (Value, Value), holds: impl FnOnce(&i64, &i64) -> bool) -> R<Value> {
    Ok(Value::Bool(holds(&mod_int(&a)?, &mod_int(&b)?)))
}

/// The interval `a..b`
pub(super) fn range(operands: (Value, Value)) -> R<Value> {
    let (lo, hi) = cast_both("IntervalValue", "DotDot", &operands)?;
    super::unlisted(Lazy::Interval(lo, hi))
}

/// The integer value of `v` for a standard-module operator, raising TLC's module `EvalException`
fn mod_int(v: &Value) -> R<i64> {
    v.as_int().map_err(in_module)
}

/// Both operands of the override `name`, which gives a `ret`, as Java casts them
fn cast_both(ret: &str, name: &str, (a, b): &(Value, Value)) -> R<(i64, i64)> {
    let method = || int_method(ret, name, 2);
    Ok((cast_int(a, method)?, cast_int(b, method)?))
}

/// The integer value of `v` as an argument of the TLC override `method` of `Integers`, whose
/// Java parameters are `IntValue`s: any other value fails the cast as TLC calls the method,
/// a runtime exception (exit 75 computing a successor) rather than a module `EvalException`
fn cast_int(v: &Value, method: impl FnOnce() -> String) -> R<i64> {
    match v {
        Value::Int(i) => Ok(*i),
        // the signature is spelled out only on the error path, as every arithmetic step
        // passes through here
        v => Err(Fault::eval(format!(
            "Attempted to apply the operator overridden by the Java method\n{},\nbut it produced the following error:\nCannot cast {} to tlc2.value.impl.IntValue",
            method(),
            v.runtime_class().java_name()
        ))),
    }
}

/// The Java signature of the `Integers` override `name` taking `arity` integers to `ret`
fn int_method(ret: &str, name: &str, arity: usize) -> String {
    let params = vec!["tlc2.value.impl.IntValue"; arity].join(",");
    format!("public static tlc2.value.impl.{ret} tlc2.module.Integers.{name}({params})")
}
