//! Types, literals and patterns as Rust source

use super::R;
use crate::ir::{ConstVal, Int, Ty};

/// Formats a Rust string literal safely (escaping quotes, backslashes, and control characters).
pub fn rust_str_lit(s: &str) -> String {
    format!("{s:?}")
}

pub(super) fn fmt_ty(t: &Ty) -> String {
    match t {
        Ty::Bool => "bool".into(),
        Ty::Int(i) => i.rust_name().into(),
        Ty::Array(elem, n) => format!("[{}; {n}]", fmt_ty(elem)),
        Ty::Tuple(ts) => match ts.as_slice() {
            [] => "()".into(),
            [only] => format!("({},)", fmt_ty(only)),
            many => {
                let parts: Vec<String> = many.iter().map(fmt_ty).collect();
                format!("({})", parts.join(", "))
            }
        },
        Ty::Unit => "()".into(),
    }
}

/// Formats an integer literal for use inside a `match` arm pattern (always a literal, never
/// a path like `i32::MIN`, so pattern matching never depends on path name resolution).
pub(super) fn fmt_int_pat(i: Int, v: i128) -> R<String> {
    if i.wrap(v) != v {
        return Err(format!("literal {v} is out of range for {i:?}"));
    }
    let suffix = i.rust_name();
    Ok(if i == Int::U128 {
        format!("{}u128", v as u128)
    } else {
        format!("{v}{suffix}")
    })
}

/// Formats an integer literal as an expression (`is_tight` indicates whether it needs no parens
/// as a method receiver or operand; negative literals are not tight because `.` binds tighter
/// than unary `-`).
pub(super) fn fmt_int_expr(i: Int, v: i128) -> R<(String, bool)> {
    if i.wrap(v) != v {
        return Err(format!("literal {v} is out of range for {i:?}"));
    }
    let suffix = i.rust_name();
    let lit = if i == Int::U128 {
        format!("{}u128", v as u128)
    } else if i.signed() && v == i.min() {
        format!("{suffix}::MIN")
    } else {
        format!("{v}{suffix}")
    };
    let tight = !lit.starts_with('-');
    Ok((lit, tight))
}

pub(super) fn fmt_const_val(v: &ConstVal, t: &Ty) -> R<String> {
    Ok(match (v, t) {
        (ConstVal::Int(x), Ty::Int(i)) => fmt_int_expr(*i, *x)?.0,
        (ConstVal::Bool(b), Ty::Bool) => b.to_string(),
        (ConstVal::Array(vs), Ty::Array(elem, _)) => {
            let parts = vs
                .iter()
                .map(|x| fmt_const_val(x, elem))
                .collect::<R<Vec<_>>>()?;
            format!("[{}]", parts.join(", "))
        }
        (ConstVal::Tuple(vs), Ty::Tuple(ts)) => {
            let parts = vs
                .iter()
                .zip(ts)
                .map(|(x, ty)| fmt_const_val(x, ty))
                .collect::<R<Vec<_>>>()?;
            match parts.as_slice() {
                [] => "()".into(),
                [only] => format!("({only},)"),
                many => format!("({})", many.join(", ")),
            }
        }
        _ => return Err(format!("constant value {v:?} does not match {t:?}")),
    })
}
