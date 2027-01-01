//! SVG's elements and points

use std::fmt::Write as _;

use super::record_fields::{field, materialized, record_fields};
use crate::diagnostic::Method;
use crate::{Atom, Budget, Interner, RecordForm, Value};
use warpspec_value::error::{Fault, R};

/// SVG's SVGElemToString: the element's tag with its attributes in the order TLC holds
/// them, its inner text with `<<` and `>>` escaped, then its children. `made` sees each
/// child's text as that child returns, before its parent's: the Java builds a `StringValue` for each, which interns it then
pub fn svg_elem_made(e: &Value, b: Budget<'_>, made: &impl Fn(&str)) -> R<String> {
    let bad = |m: String| Fault::eval(format!("SVGElemToString: {m}"));
    let Value::Rec(fs, RecordForm::Record) = e else {
        return Err(bad(format!("an SVG element must be a record, not {e}")));
    };
    let get = |f: &str| field(fs, f).ok_or_else(|| bad(format!("{e} has no field {f}")));
    let string = |f: &str| match get(f)? {
        Value::Str(s) => Ok(s.as_str()),
        v => Err(bad(format!("the {f} {v} is not a string"))),
    };
    let name = string("name")?;
    let attrs = materialized(get("attrs")?, b)?;
    let fields = record_fields(&attrs, b)?
        .ok_or_else(|| bad(format!("the attributes {attrs} are not a record")))?;
    let mut out = format!("<{name}");
    for (n, v) in crate::order::fields_in_tlc_order(&fields) {
        let Value::Str(v) = v else {
            return Err(bad(format!(
                "the attribute {} is {v}, not a string",
                n.as_str()
            )));
        };
        let _ = write!(out, " {}='{}'", n.as_str().replace('_', "-"), v.as_str());
    }
    out.push('>');
    let text_at = out.len();
    let children = get("children")?;
    // SVG snapshots a child record's values in the order TLC holds its fields
    let entries = children.snapshot(b)?.ok_or_else(|| {
        bad(format!(
            "the children {children} are not a tuple or function"
        ))
    })?;
    for (_, c) in entries {
        b.tick()?;
        let child = svg_elem_made(&c, b, made)?;
        made(&child);
        out.push_str(&child);
    }
    out.insert_str(
        text_at,
        &string("innerText")?
            .replace("<<", "&lt;&lt;")
            .replace(">>", "&gt;&gt;"),
    );
    let _ = write!(out, "</{name}>");
    Ok(out)
}

/// SVG's NodeOfRingNetwork(cx, cy, r, n, m): node `n` of `m` spaced evenly on the circle
/// of radius `r` around (cx, cy), in Java's double arithmetic truncated toward zero as its
/// (int) cast does
pub fn ring_node(args: [&Value; 5], interner: &Interner, budget: Budget<'_>) -> R<Value> {
    let [cx, cy, r, n, m] = ints("NodeOfRingNetwork", args, budget)?;
    let angle = (2.0 * std::f64::consts::PI / m as f64) * n as f64;
    Point {
        x: (cx as f64 + r as f64 * angle.cos()) as i32,
        y: (cy as f64 + r as f64 * angle.sin()) as i32,
    }
    .record(interner, budget)
}

/// SVG's PointOnLine(from, to, k): `from` moved a `k`th of the way to `to`
pub fn point_on_line(
    from: &Value,
    to: &Value,
    k: &Value,
    interner: &Interner,
    budget: Budget<'_>,
) -> R<Value> {
    // the method handle casts parameters from right to left before entering Java
    let method = Method::PointOnLine;
    let Value::Int(k) = k else {
        return Err(method.parameter_cast(k, "IntValue"));
    };
    let Value::Rec(to, RecordForm::Record) = to else {
        return Err(method.parameter_cast(to, "RecordValue"));
    };
    let Value::Rec(from, RecordForm::Record) = from else {
        return Err(method.parameter_cast(from, "RecordValue"));
    };
    let k = int32("PointOnLine", k, budget)?;
    let from = Point::parse(from, budget)?;
    let to = Point::parse(to, budget)?;
    // the difference wraps as Java's int subtraction does before it is divided
    let toward =
        |from: i32, to: i32| (from as f64 + to.wrapping_sub(from) as f64 / k as f64) as i32;
    Point {
        x: toward(from.x, to.x),
        y: toward(from.y, to.y),
    }
    .record(interner, budget)
}

/// A point in the 32-bit integers the Java computes with
struct Point {
    x: i32,
    y: i32,
}

impl Point {
    /// The point PointOnLine reads from the fields of a record
    fn parse(fields: &[(Atom, Value)], budget: Budget<'_>) -> R<Self> {
        let method = Method::PointOnLine;
        let coordinate = |name: &str| {
            match field(fields, name) {
            Some(Value::Int(i)) => int32("PointOnLine", i, budget),
            Some(v) => Err(method.cast(v)),
            None => Err(method.null(
                r#"Cannot read field "val" because the return value of "tlc2.value.impl.RecordValue.select(tlc2.value.impl.Value)" is null"#,
            )),
        }
        };
        Ok(Self {
            x: coordinate("x")?,
            y: coordinate("y")?,
        })
    }

    /// `[x |-> x, y |-> y]`, interning `x` before `y` as the Java builds it
    fn record(self, interner: &Interner, budget: Budget<'_>) -> R<Value> {
        Value::insertion_record(
            vec![
                (interner.atom("x"), Value::Int(i64::from(self.x))),
                (interner.atom("y"), Value::Int(i64::from(self.y))),
            ],
            budget,
        )
    }
}

/// `i` as TLC's 32-bit integer
fn int32(op: &str, i: &i64, budget: Budget<'_>) -> R<i32> {
    budget.java_int(*i, || {
        Fault::eval(format!("{op} of {i}, past TLC's integers"))
    })
}

/// The integers `xs`, as TLC's 32-bit integers
fn ints<const N: usize>(op: &str, xs: [&Value; N], budget: Budget<'_>) -> R<[i32; N]> {
    let mut out = [0; N];
    for (o, x) in out.iter_mut().zip(xs) {
        *o = match x {
            Value::Int(i) => int32(op, i, budget)?,
            _ => return Err(Fault::eval(format!("{op} of {x}, which is no integer"))),
        };
    }
    Ok(out)
}
