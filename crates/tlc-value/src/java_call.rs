//! The checks a Java method makes of its operands, which the table of Java calls states
//! ([`JavaCall`]), on the interpreter's values

use warpspec_sema::overrides::JavaOverride;
use warpspec_sema::overrides::call::{Check, Fails, JavaCall, Wants};
use warpspec_value::{Fault, R};

use crate::diagnostic::class_name;
use crate::{Budget, RecordForm, Value, is_unlisted, tlc_enumerable};

/// The row of a method whose operands the table states
pub(crate) fn row(id: JavaOverride) -> &'static JavaCall {
    id.call().expect("a Java method the table states")
}

/// TLC's error for `v`, an operand of `call` that fails a check as `fails` says
pub fn rejected(call: &JavaCall, fails: Fails, v: &Value, b: Budget<'_>) -> Fault {
    let printed = match fails {
        Fails::Argument { .. } | Fails::Applied { .. } => match v.argument_text(b) {
            Ok(text) => crate::formats::ppr(&text),
            Err(fault) => return fault,
        },
        Fails::Null(_) | Fails::Cast { .. } => String::new(),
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
        Fails::Argument { .. } | Fails::Applied { .. } | Fails::Null(_) => Fault::module(message),
        Fails::Cast { .. } => Fault::eval(message),
    }
}

/// Checks the value `v` as `check` of `call` does
pub fn checked(call: &JavaCall, check: Check, v: &Value, b: Budget<'_>) -> R<()> {
    let listed = |v: &Value| match v {
        Value::Lazy(l) if tlc_enumerable(v) && is_unlisted(l) => Err(Fault::unsupported(format!(
            "a Java method listing the non-enumerable set {v}"
        ))),
        v => Ok(tlc_enumerable(v)),
    };
    let meets = match check.wants {
        Wants::Sequence => v.tuple_items(b)?.is_some(),
        Wants::Tuple => matches!(v, Value::Seq(..)),
        Wants::Set | Wants::Enumerable => listed(v)?,
        Wants::NonemptySet => listed(v)? && !v.members(b)?.is_empty(),
        Wants::Function => v.is_fcn(),
        Wants::Integer => matches!(v, Value::Int(_)),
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
    };
    if meets {
        Ok(())
    } else {
        Err(rejected(call, check.fails, v, b))
    }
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
