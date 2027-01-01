//! Record fields read from a value an operator takes as a record

use crate::{Atom, Budget, Dom, Items, RecordForm, Value};
use warpspec_value::error::R;

pub(super) fn materialized(v: &Value, b: Budget<'_>) -> R<Value> {
    match v {
        Value::LazyFun(id) => b.lazy_eval()?.fun_materialize(*id),
        _ => Ok(v.clone()),
    }
}

/// The fields of `v` as TLC's `toRcd` reads them, `None` where it has no record
pub(super) fn record_fields(v: &Value, b: Budget<'_>) -> R<Option<Items<(Atom, Value)>>> {
    if !matches!(v, Value::Rec(_, RecordForm::Record)) {
        v.normalize_order_in(b)?;
    }
    Ok(match v {
        Value::Rec(fs, _) => Some(fs.clone()),
        Value::Seq(xs, Dom::Tuple | Dom::Listed | Dom::Unbuilt) if xs.is_empty() => {
            Some(Items::empty())
        }
        _ => None,
    })
}

/// Field `f` of record fields `fs`
pub(super) fn field<'a>(fs: &'a [(Atom, Value)], f: &str) -> Option<&'a Value> {
    fs.iter().find(|(a, _)| a.as_str() == f).map(|(_, v)| v)
}
