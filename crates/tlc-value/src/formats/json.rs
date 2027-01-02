//! Json's conversions, files and newline-delimited files, as the module writes them with Gson

use std::fmt::Write as _;

use super::java_text::java_lines;
use super::record_fields::{materialized, record_fields};
use crate::diagnostic::{Position, argument};
use crate::{Budget, Interner, RecordForm, Value};
use warpspec_value::error::{Fault, R};

/// Json's ToJson: `v` as the Json module's `getNode` converts it, records and functions as
/// objects (a function on 1..n as an array), sequences and sets as arrays, model values as
/// strings, written compactly as Gson writes it
pub fn to_json(v: &Value, budget: Budget<'_>) -> R<String> {
    let mut o = String::new();
    write_json(&mut o, v, budget)?;
    Ok(o)
}

/// Json's ToJsonArray: a sequence or set as an array, and a function that is not a sequence
/// as an object, as `getArrayNode` falls back to; a record it cannot convert
pub fn to_json_array(v: &Value, budget: Budget<'_>) -> R<String> {
    let mut o = String::new();
    match v {
        Value::Seq(xs, _) => write_json_array(&mut o, xs, budget)?,
        Value::Set(_) | Value::Lazy(_) => write_json_array(&mut o, &v.members(budget)?, budget)?,
        Value::Fun(..) | Value::Rec(_, RecordForm::Function) => {
            write_json_object(&mut o, v, budget)?
        }
        Value::LazyFun(id) => {
            let mat = budget.lazy_eval()?.fun_materialize(*id)?;
            return to_json_array(&mat, budget);
        }
        _ => return Err(Fault::eval(format!("ToJsonArray of {v}"))),
    }
    Ok(o)
}

/// Json's ToJsonObject: a record or function as an object
pub fn to_json_object(v: &Value, budget: Budget<'_>) -> R<String> {
    let v = &materialized(v, budget)?;
    if matches!(
        v,
        Value::Seq(
            _,
            crate::Dom::Listed | crate::Dom::Interval | crate::Dom::Unbuilt
        )
    ) {
        return to_json(v, budget);
    }
    let mut o = String::new();
    write_json_object(&mut o, v, budget)?;
    Ok(o)
}

/// The text JsonSerialize writes for `v`, which must be a sequence or record
pub fn json_file_text(v: &Value, budget: Budget<'_>) -> R<String> {
    // JsonSerialize checks conversions but writes the original value
    let v = v.tuple_candidate(budget)?;
    if v.tuple_items(budget)?.is_none() && record_fields(&v, budget)?.is_none() {
        return Err(argument(
            Position::Second,
            "JsonSerialize",
            "sequence or record",
            &v,
            budget,
        ));
    }
    to_json(&v, budget)
}

/// The text ndJsonSerialize writes for sequence `v`: each element's JSON on a line of its own
pub fn nd_json_file_text(v: &Value, budget: Budget<'_>) -> R<String> {
    let Some(xs) = v.tuple_items(budget)? else {
        return Err(argument(
            Position::Second,
            "ndJsonSerialize",
            "sequence",
            v,
            budget,
        ));
    };
    let mut text = String::new();
    for x in xs.iter() {
        write_json(&mut text, x, budget)?;
        budget.reserve_str(&mut text, 1)?;
        text.push('\n');
    }
    Ok(text)
}

/// The value JsonDeserialize reads from the text of the file at `path`, which an error names
pub fn json_file_value(
    text: &str,
    path: &str,
    interner: &Interner,
    budget: Budget<'_>,
) -> R<Value> {
    from_json(&parse_json(text, path, budget)?, interner, budget)
}

/// Parse a Json module input before interning its names in the caller's evaluation order
pub fn parse_json(text: &str, path: &str, budget: Budget<'_>) -> R<serde_json::Value> {
    if text.starts_with('\u{feff}') {
        return Err(Fault::unsupported(format!(
            "JsonDeserialize of {path}, which starts with a byte order mark Gson reads past in a way the interpreter does not reproduce"
        )));
    }
    budget.admit(text.len() as u64)?;
    serde_json::from_str(text).or_else(|e| {
        let Some(quoted) = quote_json(text) else {
            return Err(unparsed(path, e));
        };
        budget.admit(quoted.len() as u64)?;
        serde_json::from_str(&quoted).map_err(|_| unparsed(path, e))
    })
}

// translate Gson's single-quoted strings and bare field names, leaving the
// structure and all other literals to the JSON parser
fn quote_json(text: &str) -> Option<String> {
    let mut out = String::with_capacity(text.len());
    let mut chars = text.chars().peekable();
    while let Some(c) = chars.next() {
        match c {
            '"' | '\'' => {
                out.push('"');
                loop {
                    match chars.next()? {
                        end if end == c => break,
                        '\\' => match chars.next()? {
                            '\'' => out.push('\''),
                            escaped => {
                                out.push('\\');
                                out.push(escaped);
                            }
                        },
                        '"' => out.push_str("\\\""),
                        ch => out.push(ch),
                    }
                }
                out.push('"');
            }
            ch if (ch.is_ascii_alphabetic() || ch == '_')
                && out.trim_end().ends_with(['{', ',']) =>
            {
                let start = out.len();
                out.push(ch);
                while let Some(ch) = chars.next_if(|x| x.is_ascii_alphanumeric() || *x == '_') {
                    out.push(ch);
                }
                if chars.clone().find(|ch| !ch.is_ascii_whitespace()) == Some(':') {
                    out.insert(start, '"');
                    out.push('"');
                }
            }
            _ => out.push(c),
        }
    }
    Some(out)
}

/// Gson accepts additional syntax, so a parse failure is not a TLC verdict
fn unparsed(path: &str, e: serde_json::Error) -> Fault {
    Fault::unsupported(format!(
        "reading {path}, which is not strict JSON ({e}), and which Gson's lenient parser may read"
    ))
}

/// The sequence ndJsonDeserialize reads from the text of the file at `path`, one value for
/// each line that is not blank
pub fn nd_json_file_value(
    text: &str,
    path: &str,
    interner: &Interner,
    budget: Budget<'_>,
) -> R<Value> {
    parse_nd_json(text, path, budget, |j| from_json(j, interner, budget))
}

/// Decode one value per nonblank Java line, preserving the file's interning order
pub fn parse_nd_json(
    text: &str,
    path: &str,
    budget: Budget<'_>,
    mut decode: impl FnMut(&serde_json::Value) -> R<Value>,
) -> R<Value> {
    let mut out = Vec::new();
    // Java's readLine ends a line at \n, \r or \r\n, and its trim drops every control
    // character and space at either end, and nothing else
    for (i, line) in java_lines(text).into_iter().enumerate() {
        // empty lines are skipped, as the ndjson spec says
        let line = line.trim_matches(|c: char| c <= ' ');
        if line.is_empty() {
            continue;
        }
        let j = parse_json(line, &format!("{path} at line {}", i + 1), budget)?;
        budget.push(&mut out, decode(&j)?)?;
    }
    Value::seq(out, budget)
}

/// `s` as a JSON string, escaped as Gson escapes it
fn json_string(o: &mut String, s: &str, b: Budget<'_>) -> R<()> {
    b.reserve_str(o, s.len().saturating_mul(6).saturating_add(2))?;
    o.push('"');
    for c in s.chars() {
        match c {
            '"' => o.push_str("\\\""),
            '\\' => o.push_str("\\\\"),
            '\n' => o.push_str("\\n"),
            '\r' => o.push_str("\\r"),
            '\t' => o.push_str("\\t"),
            '\u{8}' => o.push_str("\\b"),
            '\u{c}' => o.push_str("\\f"),
            // Gson escapes the JavaScript line terminators too
            '\u{2028}' | '\u{2029}' => {
                let _ = write!(o, "\\u{:04x}", c as u32);
            }
            c if (c as u32) < 0x20 => {
                let _ = write!(o, "\\u{:04x}", c as u32);
            }
            c => o.push(c),
        }
    }
    o.push('"');
    Ok(())
}

fn write_json(o: &mut String, v: &Value, budget: Budget<'_>) -> R<()> {
    budget.tick()?;
    budget.reserve_str(o, 22)?;
    match v {
        Value::Bool(b) => o.push_str(if *b { "true" } else { "false" }),
        Value::Int(i) => {
            let _ = write!(o, "{i}");
        }
        Value::Str(s) | Value::Model(s) => json_string(o, s.as_str(), budget)?,
        Value::Seq(xs, _) => write_json_array(o, xs, budget)?,
        Value::Lazy(_) if !crate::tlc_enumerable(v) => {
            return Err(Fault::eval(
                "Cannot convert value: unsupported value type tlc2.value.impl.UserValue",
            ));
        }
        Value::Set(_) | Value::Lazy(_) => write_json_array(o, &v.members(budget)?, budget)?,
        Value::Rec(..) | Value::Fun(..) => write_json_object(o, v, budget)?,
        Value::LazyFun(id) => {
            let mat = budget.lazy_eval()?.fun_materialize(*id)?;
            write_json(o, &mat, budget)?;
        }
        Value::Misread(m) => write_json(o, m.look(), budget)?,
    }
    Ok(())
}

fn write_json_array(o: &mut String, xs: &[Value], budget: Budget<'_>) -> R<()> {
    budget.reserve_str(o, 2)?;
    o.push('[');
    for (i, x) in xs.iter().enumerate() {
        budget.reserve_str(o, 1)?;
        if i > 0 {
            o.push(',');
        }
        write_json(o, x, budget)?;
    }
    budget.reserve_str(o, 1)?;
    o.push(']');
    Ok(())
}

/// A record or function as a JSON object: a key that is not a string is written as TLC
/// prints it, and a tuple's keys are its 0-based positions, as `getObjectNode` writes them
fn write_json_object(o: &mut String, v: &Value, budget: Budget<'_>) -> R<()> {
    if let Value::LazyFun(id) = v {
        let mat = budget.lazy_eval()?.fun_materialize(*id)?;
        return write_json_object(o, &mat, budget);
    }
    budget.reserve_str(o, 2)?;
    o.push('{');
    let mut first = true;
    let mut field = |key: &str, x: &Value| -> R<()> {
        budget.reserve_str(o, 1)?;
        if !first {
            o.push(',');
        }
        first = false;
        json_string(o, key, budget)?;
        budget.reserve_str(o, 1)?;
        o.push(':');
        write_json(o, x, budget)
    };
    match v {
        Value::Rec(fs, _) => {
            for (a, x) in crate::order::fields_in_tlc_order(fs) {
                field(a.as_str(), x)?;
            }
        }
        Value::Seq(xs, _) => {
            for (i, x) in xs.iter().enumerate() {
                field(&i.to_string(), x)?;
            }
        }
        Value::Fun(kv, _) => {
            // unlike record names, distinct TLC keys can print as the same JSON key
            budget.admit_items::<String>(kv.len())?;
            let mut keys = std::collections::HashSet::new();
            keys.try_reserve(kv.len())
                .map_err(|_| Fault::unsupported("JSON key allocation failed"))?;
            for (k, x) in v.print_entries(kv, true)? {
                let key = match k {
                    Value::Str(s) => {
                        budget.admit(s.as_str().len() as u64)?;
                        s.as_str().to_owned()
                    }
                    _ => k.to_tla_string(budget)?,
                };
                if keys.contains(&key) {
                    return Err(Fault::unsupported(format!(
                        "the JSON object of {v}, which has the key {key:?} twice"
                    )));
                }
                field(&key, x)?;
                keys.insert(key);
            }
        }
        _ => return Err(Fault::eval(format!("{v} as a JSON object"))),
    }
    budget.reserve_str(o, 1)?;
    o.push('}');
    Ok(())
}

/// JSON fields in file order for both checkers
///
/// TLC prints an empty object as `[]` even though it compares equal to `<<>>`.
/// A check that merges those two states cannot reconstruct the original trace
pub fn json_fields(
    object: &serde_json::Map<String, serde_json::Value>,
) -> R<impl ExactSizeIterator<Item = (&String, &serde_json::Value)>> {
    if object.is_empty() {
        return Err(Fault::unsupported(
            "an empty JSON object that TLC prints unlike <<>>",
        ));
    }
    Ok(object.iter())
}

/// JSON arrays become tuples and objects become records
/// Numbers use Gson integer conversion, and object keys are interned before values
fn from_json(j: &serde_json::Value, interner: &Interner, budget: Budget<'_>) -> R<Value> {
    use serde_json::Value as J;
    Ok(match j {
        J::Array(xs) => Value::seq(
            budget.try_collect(xs.iter().map(|x| from_json(x, interner, budget)))?,
            budget,
        )?,
        J::Object(m) => Value::insertion_record(
            budget.try_collect(json_fields(m)?.map(|(k, v)| {
                let k = interner.atom(k);
                Ok((k, from_json(v, interner, budget)?))
            }))?,
            budget,
        )?,
        J::Bool(b) => Value::Bool(*b),
        J::String(s) => Value::Str(interner.atom(s)),
        J::Number(n) => Value::Int(gson_int(n, budget)?),
        J::Null => return Err(Fault::eval("JSON null has no TLA+ value")),
    })
}

/// Gson uses the low word in TLC mode. Math mode requires an exact Java integer
pub fn gson_int(n: &serde_json::Number, budget: Budget<'_>) -> R<i64> {
    if let Some(i) = n
        .as_i64()
        .map(i128::from)
        .or_else(|| n.as_u64().map(i128::from))
    {
        return match budget.integers {
            warpspec_sema::IntegerPolicy::Tlc32 => Ok(i64::from(i as i32)),
            warpspec_sema::IntegerPolicy::Math => i32::try_from(i)
                .map(i64::from)
                .map_err(|_| Fault::unsupported(format!("JSON integer {n} outside 32-bit range"))),
        };
    }
    Err(Fault::unsupported(format!(
        "the JSON number {n}, which Gson narrows from its exact decimal value"
    )))
}
