//! The checks a Java method makes of its operands, which the table of Java calls states
//! ([`JavaCall`]), on the interpreter's values

use warpspec_sema::overrides::JavaOverride;
use warpspec_sema::overrides::call::{Check, Fails, JavaCall, Wants};
use warpspec_value::{Fault, R};

use crate::diagnostic::class_name;
use crate::{Budget, RecordForm, Value, finite_val, is_unlisted, tlc_enumerable};

/// The row of a method whose operands the table states
pub(crate) fn row(id: JavaOverride) -> &'static JavaCall {
    id.call().expect("a Java method the table states")
}

/// TLC's error for `v`, an operand of `call` that fails a check as `fails` says
pub fn rejected(call: &JavaCall, fails: Fails, v: &Value, b: Budget<'_>) -> Fault {
    let printed = if fails.prints() {
        match v.argument_text(b) {
            Ok(text) => crate::formats::ppr(&text),
            Err(fault) => return wrapped(call, fault),
        }
    } else {
        String::new()
    };
    failed(call, fails, class_name(v), &printed)
}

/// TLC's error for an operand of the class `class`, printed as `printed`
pub fn failed(call: &JavaCall, fails: Fails, class: &str, printed: &str) -> Fault {
    let message = fails.message(class, printed);
    let message = if fails.raised_by_method() {
        message
    } else {
        call.exception(&message)
    };
    match fails {
        Fails::Argument { .. } | Fails::Applied { .. } | Fails::Computed(_) | Fails::Null(_) => {
            Fault::module(message)
        }
        Fails::Cast { .. } => Fault::eval(message),
    }
}

/// `fault` as it leaves the method `call`, which gives its signature to every Java exception
/// but the ones TLC's own modules raise
pub fn wrapped(call: &JavaCall, fault: Fault) -> Fault {
    match fault {
        Fault::Eval(m) | Fault::Method(m) => Fault::eval(call.exception(&m)),
        Fault::Sourced(m) => Fault::eval(call.exception(&m)).sourced(),
        other => other,
    }
}

/// Checks the value `v` as `check` of `call` does
pub fn checked(call: &JavaCall, check: Check, v: &Value, b: Budget<'_>) -> R<()> {
    if meets(check.wants, v, b).map_err(|fault| wrapped(call, fault))? {
        Ok(())
    } else {
        Err(rejected(call, check.fails, v, b))
    }
}

/// Whether the value `v` is what a method wants
fn meets(wants: Wants, v: &Value, b: Budget<'_>) -> R<bool> {
    let listed = |v: &Value| match v {
        // one with a part that cannot be listed passes, and fails as it is
        Value::Lazy(l) if tlc_enumerable(v) && is_unlisted(l) => v.members(b).map(|_| true),
        v => Ok(tlc_enumerable(v)),
    };
    Ok(match wants {
        Wants::Sequence => v.tuple_items(b)?.is_some(),
        Wants::Tuple => matches!(v, Value::Seq(..)),
        Wants::Set => listed(v)?,
        Wants::Enumerable => tlc_enumerable(v),
        Wants::NonemptySet => listed(v)? && !v.members(b)?.is_empty(),
        Wants::FiniteSet => tlc_enumerable(v) && finite_val(v, b)?,
        Wants::Function => v.is_fcn(),
        Wants::Integer => matches!(v, Value::Int(_)),
        Wants::Natural => matches!(v, Value::Int(0..)),
        Wants::Text => matches!(v, Value::Str(_)),
        Wants::CounterExample if !v.is_fcn() => false,
        Wants::CounterExample => {
            return Err(Fault::unsupported(
                "whether a value is the one `CounterExample` gives",
            ));
        }
        Wants::Record => matches!(v, Value::Rec(_, RecordForm::Record)),
        Wants::Fields => fields(v, b)?.is_some(),
        Wants::SetField(name) => match fields(v, b)? {
            Some(fields) => match fields.iter().find(|(k, _)| k.as_str() == name) {
                Some((_, field)) => listed(field)?,
                None => false,
            },
            None => false,
        },
        Wants::Operator | Wants::OperatorUnlessEmpty => {
            return Err(Fault::unsupported(
                "a value where a Java method takes an operator",
            ));
        }
    })
}

/// TLC's error for `v`, the only operand of `id`, which fails the method's check
pub fn refused(id: JavaOverride, v: &Value, b: Budget<'_>) -> Fault {
    let call = row(id);
    let check = call
        .checks()
        .next()
        .expect("a method that checks its operand");
    rejected(call, check.fails, v, b)
}

/// Checks the operands of `id`, a method that takes only values, in the method's order
pub fn check_values(id: JavaOverride, vals: &[&Value], b: Budget<'_>) -> R<&'static JavaCall> {
    let call = row(id);
    for check in call.checks() {
        checked(call, check, vals[check.operand], b)?;
    }
    Ok(call)
}

/// The fields of a value `toRcd` converts, none for any other
fn fields(v: &Value, b: Budget<'_>) -> R<Option<Vec<(crate::Atom, Value)>>> {
    let names = |k: &Value| match k {
        Value::Str(name) => Some(name.clone()),
        _ => None,
    };
    let Some(entries) = v.graph(b)? else {
        return Ok(None);
    };
    Ok(entries
        .into_iter()
        .map(|(k, v)| Some((names(&k)?, v)))
        .collect())
}
