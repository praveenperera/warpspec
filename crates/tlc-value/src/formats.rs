//! Pure CSV, JSON, statistics, SVG and TLC pretty-print operations
use std::fmt::Write as _;

use crate::diagnostic::{Method, Position, argument};
use crate::{Atom, Budget, Interner, Items, RecordForm, Value, unsorted_enum};
use warpspec_value::error::{Fault, R};

const LINE_END: &str = if cfg!(windows) { "\r\n" } else { "\n" };

fn materialized(v: &Value, b: Budget<'_>) -> R<Value> {
    match v {
        Value::LazyFun(id) => b.lazy_eval()?.fun_materialize(*id),
        _ => Ok(v.clone()),
    }
}

/// Java's `String.format(template, params)` for the string parameters CSVWrite passes:
/// `%[index$][flags][width][.precision]conversion`, where `index` is a position or `<` for
/// the last one used. A string takes `s`, `b` (true) and `h` (its hash in hex), each
/// upper-cased as `S`, `B` and `H`, with only the `-` flag; `%%` and `%n` take none. Any
/// other conversion, or a flag a string cannot take, fails with the message Java's does,
/// naming CSVWrite, which a caller for another operator replaces
pub fn java_format(template: &str, params: &[String]) -> R<String> {
    let fail = |m: String| Fault::eval(format!("CSVWrite: {m}"));
    let mut out = String::new();
    let mut next = 0usize;
    let mut last: Option<usize> = None;
    let cs: Vec<char> = template.chars().collect();
    let mut i = 0;
    while i < cs.len() {
        if cs[i] != '%' {
            out.push(cs[i]);
            i += 1;
            continue;
        }
        let start = i;
        i += 1;
        let digits = |i: &mut usize| {
            let from = *i;
            while *i < cs.len() && cs[*i].is_ascii_digit() {
                *i += 1;
            }
            cs[from..*i].iter().collect::<String>()
        };
        // an explicit index is digits followed by `$`; otherwise the digits are flags and width
        let mut index = None;
        let save = i;
        let d = digits(&mut i);
        if !d.is_empty() && cs.get(i) == Some(&'$') {
            i += 1;
            // Java's Formatter takes an index from 1 to its largest int, else throws
            if !matches!(d.parse::<i32>(), Ok(n) if n > 0) {
                return Err(fail(format!("Illegal format argument index = {d}")));
            }
            index = Some(d);
        } else {
            i = save;
        }
        let mut flags = String::new();
        while let Some(&f) = cs.get(i).filter(|f| "-#+ 0,(<".contains(**f)) {
            if flags.contains(f) {
                return Err(fail(format!("Flags = '{f}'")));
            }
            flags.push(f);
            i += 1;
        }
        let width = digits(&mut i);
        let precision = if cs.get(i) == Some(&'.') {
            i += 1;
            Some(digits(&mut i))
        } else {
            None
        };
        let Some(&conv) = cs.get(i) else {
            return Err(fail(format!(
                "Format specifier '{}'",
                cs[start..].iter().collect::<String>()
            )));
        };
        i += 1;
        let spec: String = cs[start..i].iter().collect();
        // Java reads both as an int, and a width it would pad to gigabytes is refused here
        // rather than allocated
        const MAX_PAD: usize = 1 << 20;
        let bounded = |n: &str| -> R<usize> {
            match n.parse::<i32>() {
                Ok(v) if (v as usize) <= MAX_PAD => Ok(v as usize),
                Ok(_) => Err(Fault::unsupported(format!(
                    "CSVWrite: width or precision {n} is past the {MAX_PAD} warpspec writes"
                ))),
                Err(_) => Err(fail(n.to_string())),
            }
        };
        let width = if width.is_empty() {
            None
        } else {
            Some(bounded(&width)?)
        };
        let precision = match precision {
            // `%.s` names no precision, so Java reads the `.` as the conversion
            Some(p) if p.is_empty() => return Err(fail("Conversion = '.'".into())),
            Some(p) => Some(bounded(&p)?),
            None => None,
        };
        let left = flags.contains('-');
        if left && width.is_none() {
            return Err(fail(spec));
        }
        // Java pads to a width in UTF-16 units, so a character past the BMP counts twice
        let pad = |text: String| match width {
            Some(w) if text.encode_utf16().count() < w => {
                let fill = " ".repeat(w - text.encode_utf16().count());
                if left { text + &fill } else { fill + &text }
            }
            _ => text,
        };
        match conv {
            '%' | 'n' => {
                if let Some(f) = flags.chars().find(|f| *f != '-') {
                    return Err(fail(format!("Flags = '{f}'")));
                }
                if let Some(p) = precision {
                    return Err(fail(p.to_string()));
                }
                if conv == 'n' {
                    if let Some(w) = width {
                        return Err(fail(w.to_string()));
                    }
                    out.push_str(LINE_END);
                } else {
                    out.push_str(&pad("%".into()));
                }
            }
            's' | 'S' | 'b' | 'B' | 'h' | 'H' => {
                // `#` needs a Formattable, which no string is
                if let Some(f) = flags.chars().find(|f| !"-<".contains(*f)) {
                    return Err(fail(format!("Conversion = {conv}, Flags = {f}")));
                }
                let at = if flags.contains('<') {
                    last
                } else if let Some(n) = &index {
                    n.parse::<usize>().ok().and_then(|n| n.checked_sub(1))
                } else {
                    next += 1;
                    Some(next - 1)
                };
                let Some(p) = at.and_then(|a| params.get(a)) else {
                    return Err(fail(format!("Format specifier '{spec}'")));
                };
                last = at;
                let text = match conv.to_ascii_lowercase() {
                    's' => p.clone(),
                    'b' => "true".into(),
                    _ => {
                        let h = p
                            .encode_utf16()
                            .fold(0i32, |h, u| h.wrapping_mul(31).wrapping_add(i32::from(u)));
                        format!("{:x}", h as u32)
                    }
                };
                let text = match precision {
                    // Java cuts at a UTF-16 unit, which may split a character past the BMP
                    Some(_) if text.chars().any(|c| c.len_utf16() > 1) => {
                        return Err(Fault::unsupported(format!(
                            "the format {spec} of {text:?}, which Java cuts in UTF-16 units, past what the interpreter reproduces"
                        )));
                    }
                    Some(n) => text.chars().take(n).collect(),
                    None => text,
                };
                let text = if conv.is_ascii_uppercase() {
                    text.to_uppercase()
                } else {
                    text
                };
                out.push_str(&pad(text));
            }
            'c' | 'C' | 'd' | 'o' | 'x' | 'X' | 'e' | 'E' | 'f' | 'g' | 'G' | 'a' | 'A' | 't'
            | 'T' => return Err(fail(format!("{conv} != java.lang.String"))),
            c => return Err(fail(format!("Conversion = '{c}'"))),
        }
    }
    Ok(out)
}

/// The lines of `text` as Java's `Files.readAllLines` reads them: split at `\n`, `\r` or
/// `\r\n`, with no empty line after a final line break
pub fn java_lines(text: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let mut rest = text;
    while !rest.is_empty() {
        match rest.find(['\n', '\r']) {
            Some(i) => {
                out.push(&rest[..i]);
                let skip = if rest[i..].starts_with("\r\n") { 2 } else { 1 };
                rest = &rest[i + skip..];
            }
            None => {
                out.push(rest);
                break;
            }
        }
    }
    out
}

/// `line.split(delim)` as Java computes it for a delimiter with no regular expression
/// syntax: trailing empty strings dropped, and the whole line for one with no delimiter.
/// A delimiter Java reads as a regular expression is refused
pub fn java_split(line: &str, delim: &str) -> R<Vec<String>> {
    const META: &str = ".$|()[{^?*+\\";
    if delim.is_empty() || delim.chars().any(|c| META.contains(c)) {
        return Err(Fault::unsupported(format!(
            "CSVRead with the delimiter \"{delim}\", which Java reads as a regular expression"
        )));
    }
    if line.is_empty() {
        return Ok(vec![String::new()]);
    }
    let mut parts: Vec<String> = line.split(delim).map(str::to_string).collect();
    while parts.len() > 1 && parts.last().is_some_and(String::is_empty) {
        parts.pop();
    }
    // a line of delimiters alone splits into nothing
    if parts.len() == 1 && parts[0].is_empty() {
        parts.clear();
    }
    Ok(parts)
}

/// `s` as Java's `Double.parseDouble` reads it: `None` for what Java rejects, and a refusal
/// for a hexadecimal form too long to round as Java does
pub fn java_parse_double(s: &str) -> Option<R<f64>> {
    // Java trims every character up to the space
    let t = s.trim_matches(|c: char| c <= ' ');
    let (neg, body) = match t.as_bytes().first() {
        Some(b'-') => (true, &t[1..]),
        Some(b'+') => (false, &t[1..]),
        _ => (false, t),
    };
    if body.starts_with(['+', '-']) {
        return None;
    }
    let sign = |x: f64| if neg { -x } else { x };
    match body {
        "NaN" => return Some(Ok(f64::NAN)),
        "Infinity" => return Some(Ok(sign(f64::INFINITY))),
        _ => {}
    }
    // a float type suffix, which Java accepts on either form
    let body = body.strip_suffix(['f', 'F', 'd', 'D']).unwrap_or(body);
    if let Some(hex) = body.strip_prefix("0x").or_else(|| body.strip_prefix("0X")) {
        let (mant, exp) = hex.split_once(['p', 'P'])?;
        let (int, frac) = mant.split_once('.').unwrap_or((mant, ""));
        let digits = format!("{int}{frac}");
        if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_hexdigit()) {
            return None;
        }
        let magnitude = exp.strip_prefix(['+', '-']).unwrap_or(exp);
        if magnitude.is_empty() || !magnitude.bytes().all(|b| b.is_ascii_digit()) {
            return None;
        }
        let digits = digits.trim_start_matches('0');
        // 13 hex digits hold a double's 53 bits exactly, so no rounding is left to differ
        if digits.len() > 13 {
            return Some(Err(Fault::unsupported(format!(
                "a hexadecimal significance of {} digits, which warpspec does not round",
                digits.len()
            ))));
        }
        let m = u64::from_str_radix(if digits.is_empty() { "0" } else { digits }, 16).ok()?;
        // after the syntax check, only overflow can fail and the sign decides the limit
        let e = exp
            .parse::<i32>()
            .unwrap_or_else(|_| {
                if exp.starts_with('-') {
                    i32::MIN
                } else {
                    i32::MAX
                }
            })
            .saturating_sub(i32::try_from(frac.len()).ok()?.saturating_mul(4));
        // the 52-bit mantissa cannot reach half the least subnormal below exponent -1126
        // keep both factors normal until the last multiply rounds to a subnormal
        let x = match e {
            _ if m == 0 => 0.0,
            ..=-1127 => 0.0,
            -1126..=-1023 => (m as f64 * 2f64.powi(e + 1022)) * f64::MIN_POSITIVE,
            1024.. => f64::INFINITY,
            _ => m as f64 * 2f64.powi(e),
        };
        return Some(Ok(sign(x)));
    }
    // Rust also reads "inf" and "nan", which Java does not
    if !body
        .bytes()
        .all(|b| b.is_ascii_digit() || matches!(b, b'.' | b'e' | b'E' | b'+' | b'-'))
    {
        return None;
    }
    body.parse::<f64>().ok().map(|x| Ok(sign(x)))
}

fn record_fields(v: &Value, b: Budget<'_>) -> R<Option<Items<(Atom, Value)>>> {
    if !matches!(v, Value::Rec(_, RecordForm::Record)) {
        v.normalize_order_in(b)?;
    }
    Ok(match v {
        Value::Rec(fs, _) => Some(fs.clone()),
        Value::Seq(xs, crate::Dom::Tuple | crate::Dom::Listed | crate::Dom::Unbuilt)
            if xs.is_empty() =>
        {
            Some(Items::empty())
        }
        _ => None,
    })
}

/// Field `f` of record fields `fs`
fn field<'a>(fs: &'a [(Atom, Value)], f: &str) -> Option<&'a Value> {
    fs.iter().find(|(a, _)| a.as_str() == f).map(|(_, v)| v)
}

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
        Value::Set(_) | Value::Lazy(_) => write_json_array(o, &v.members(budget)?, budget)?,
        Value::Rec(..) | Value::Fun(..) => write_json_object(o, v, budget)?,
        Value::LazyFun(id) => {
            let mat = budget.lazy_eval()?.fun_materialize(*id)?;
            write_json(o, &mat, budget)?;
        }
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

/// Statistics' ChiSquare as Apache Commons Math's `ChiSquareTest.chiSquareTest(expected,
/// observed, alpha)` decides it, negated: TRUE when the test does not reject that the
/// observed counts follow the expected ones at significance `alpha`. The counts pair up in
/// the order of their functions' domains, a record's in its stored order, which is TLC's
pub fn chi_square(expected: &Value, actual: &Value, alpha: &str, budget: Budget<'_>) -> R<Value> {
    let bad = |m: String| Fault::eval(format!("ChiSquare: {m}"));
    // Java normalizes and converts both arguments before it casts the first count
    let convert = |f: &Value, slot| -> R<Value> {
        if unsorted_enum(f).is_some() {
            f.members(budget)
                .map_err(|fault| Method::ChiSquare.wrap(fault.wrapped()))?;
        }
        let f = materialized(f, budget)?;
        f.normalize_order_in(budget)?;
        f.to_fcn_rcd(budget)?.ok_or_else(|| {
            Method::ChiSquare.null(&format!(
                r#"Cannot invoke "tlc2.value.impl.Value.toString()" because "<local{slot}>" is null"#,
            ))
        })
    };
    let expected = convert(expected, 0)?;
    let actual = convert(actual, 1)?;
    let counts = |f: &Value| -> R<Vec<i64>> {
        let count = |v: &Value| match v {
            Value::Int(i) => Ok(*i),
            _ => Err(Method::ChiSquare.cast(v)),
        };
        match f {
            Value::Seq(xs, _) => budget.try_collect(xs.iter().map(count)),
            Value::Rec(fs, _) => budget.try_collect(fs.iter().map(|(_, v)| count(v))),
            Value::Fun(kv, _) => budget.try_collect(kv.iter().map(|(_, v)| count(v))),
            _ => unreachable!("converted function has a graph"),
        }
    };
    let (e, o) = (counts(&expected)?, counts(&actual)?);
    let alpha = java_parse_double(alpha)
        .ok_or_else(|| Method::ChiSquare.core(&format!("For input string: \"{alpha}\"")))??;
    // a NaN passes the Java's range check, and its test then never rejects
    if alpha <= 0.0 || alpha > 0.5 {
        return Err(bad(format!("the significance {alpha} is outside (0, 0.5]")));
    }
    if e.len() < 2 {
        return Err(bad(format!("{} expected counts, fewer than 2", e.len())));
    }
    if e.len() != o.len() {
        return Err(bad(format!(
            "{} expected counts against {} observed",
            e.len(),
            o.len()
        )));
    }
    if e.iter().any(|&x| x <= 0) || o.iter().any(|&x| x < 0) {
        return Err(bad(
            "an expected count that is not positive or a negative observed one".into(),
        ));
    }
    let (se, so): (f64, f64) = (
        e.iter().map(|&x| x as f64).sum(),
        o.iter().map(|&x| x as f64).sum(),
    );
    // commons-math rescales the expected counts when the totals differ
    let ratio = if (se - so).abs() > 10e-6 {
        so / se
    } else {
        1.0
    };
    let stat: f64 = e
        .iter()
        .zip(&o)
        .map(|(&e, &o)| {
            let e = ratio * e as f64;
            let d = o as f64 - e;
            d * d / e
        })
        .sum();
    let df = (e.len() - 1) as f64;
    let Some(below) = regularized_gamma_p(df / 2.0, stat / 2.0) else {
        return Err(Fault::unsupported(format!(
            "ChiSquare's continued fraction for the statistic {stat} fails to converge, which commons-math raises in words of its own"
        )));
    };
    let p = 1.0 - below;
    // commons-math's log-gamma and FastMath round otherwise than these, by far less than
    // this band, so a p-value inside it is no decision this computation can make as the Java
    // does
    if (p - alpha).abs() <= 1e-9 * alpha + 1e-15 {
        return Err(Fault::unsupported(format!(
            "ChiSquare's p-value {p} lies within the rounding error of the significance {alpha}, where commons-math's own arithmetic decides the test"
        )));
    }
    // the Java answers FALSE only when the test rejects, so a p-value that is NaN, as when
    // every observed count is 0, answers TRUE
    Ok(Value::Bool(
        p.partial_cmp(&alpha) != Some(std::cmp::Ordering::Less),
    ))
}

/// The regularized lower incomplete gamma function P(a, x) as commons-math 3.2's
/// `Gamma.regularizedGammaP` computes it: the series below `a + 1`, and above it 1 less the
/// continued fraction for Q by the modified Lentz method; None where that fraction diverges
/// or fails to converge, which the Java raises
fn regularized_gamma_p(a: f64, x: f64) -> Option<f64> {
    const EPS: f64 = 1e-14;
    if a.is_nan() || x.is_nan() || a <= 0.0 || x < 0.0 {
        return Some(f64::NAN);
    }
    if x == 0.0 {
        return Some(0.0);
    }
    let front = || (-x + a * x.ln() - ln_gamma(a)).exp();
    if x < a + 1.0 {
        let (mut n, mut an) = (0.0, 1.0 / a);
        let mut sum = an;
        while (an / sum).abs() > EPS && sum < f64::INFINITY {
            n += 1.0;
            an *= x / (a + n);
            sum += an;
        }
        return Some(if sum.is_infinite() {
            1.0
        } else {
            front() * sum
        });
    }
    // Q(a, x) = front / (b0 + a1 / (b1 + a2 / ...)), which the Java takes as front times the
    // reciprocal of the fraction
    let small = 1e-50;
    let ca = |n: f64| 2.0 * n + 1.0 - a + x;
    let cb = |n: f64| n * (a - n);
    let mut h = ca(0.0);
    if h.abs() <= small {
        h = small;
    }
    let (mut d, mut c) = (0.0, h);
    let mut n = 1.0;
    loop {
        // the Java iterates up to Integer.MAX_VALUE times, so one this slow is left to it
        if n >= 100_000.0 {
            return None;
        }
        let mut dn = ca(n) + cb(n) * d;
        if dn.abs() <= small {
            dn = small;
        }
        let mut cn = ca(n) + cb(n) / c;
        if cn.abs() <= small {
            cn = small;
        }
        dn = 1.0 / dn;
        let delta = cn * dn;
        h *= delta;
        if !h.is_finite() {
            return None;
        }
        if (delta - 1.0).abs() < EPS {
            break;
        }
        d = dn;
        c = cn;
        n += 1.0;
    }
    Some(1.0 - front() * (1.0 / h))
}

/// ln Γ(x) for x > 0, by the Lanczos approximation (g = 7, 9 terms), accurate to about 15
/// digits
fn ln_gamma(x: f64) -> f64 {
    const G: f64 = 7.0;
    const C: [f64; 9] = [
        0.999_999_999_999_809_9,
        676.520_368_121_885_1,
        -1_259.139_216_722_402_8,
        771.323_428_777_653_1,
        -176.615_029_162_140_6,
        12.507_343_278_686_905,
        -0.138_571_095_265_720_12,
        9.984_369_578_019_572e-6,
        1.505_632_735_149_311_6e-7,
    ];
    if x < 0.5 {
        // reflection
        let pi = std::f64::consts::PI;
        return (pi / (pi * x).sin()).ln() - ln_gamma(1.0 - x);
    }
    let x = x - 1.0;
    let mut a = C[0];
    let t = x + G + 0.5;
    for (i, c) in C.iter().enumerate().skip(1) {
        a += c / (x + i as f64);
    }
    0.5 * (2.0 * std::f64::consts::PI).ln() + (x + 0.5) * t.ln() - t + a.ln()
}

/// SVG's SVGElemToString: the element's tag with its attributes in the order TLC holds
/// them, its inner text with `<<` and `>>` escaped, then its children
pub fn svg_elem(e: &Value, b: Budget<'_>) -> R<String> {
    svg_elem_made(e, b, &|_| ())
}

/// [`svg_elem`], where `made` sees each child's text as that child returns, before its
/// parent's: the Java builds a `StringValue` for each, which interns it then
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
    let x = (cx as f64 + r as f64 * angle.cos()) as i32;
    let y = (cy as f64 + r as f64 * angle.sin()) as i32;
    point(x, y, interner, budget)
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
    let at = |p: &[(Atom, Value)], f: &str| {
        match field(p, f) {
        Some(Value::Int(i)) => int32("PointOnLine", i, budget),
        Some(v) => Err(method.cast(v)),
        None => Err(method.null(r#"Cannot read field "val" because the return value of "tlc2.value.impl.RecordValue.select(tlc2.value.impl.Value)" is null"#)),
    }
    };
    let (fx, fy, tx, ty) = (at(from, "x")?, at(from, "y")?, at(to, "x")?, at(to, "y")?);
    // the difference wraps as Java's int subtraction does before it is divided
    let x = (fx as f64 + tx.wrapping_sub(fx) as f64 / k as f64) as i32;
    let y = (fy as f64 + ty.wrapping_sub(fy) as f64 / k as f64) as i32;
    point(x, y, interner, budget)
}

/// `[x |-> x, y |-> y]`, interning `x` before `y` as the Java builds it
fn point(x: i32, y: i32, interner: &Interner, budget: Budget<'_>) -> R<Value> {
    Value::insertion_record(
        vec![
            (interner.atom("x"), Value::Int(x as i64)),
            (interner.atom("y"), Value::Int(y as i64)),
        ],
        budget,
    )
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

/// Value text `v` formatted to 80 columns as TLC's `Values.ppr` (`tlc2.pprint.PrettyPrint.mypp`)
pub fn ppr(v: &str) -> String {
    pprint::mypp(v, 80)
}

/// What TLC writes for one `Print` or `PrintT` of the values whose text is `values`
/// (`TLC.Print`, `TLC.PrintT`): each laid out by [`ppr`], two spaces apart, so a value wider
/// than TLC's line takes several lines
pub fn print_text<S: AsRef<str>>(values: &[S]) -> String {
    values
        .iter()
        .map(|v| ppr(v.as_ref()))
        .collect::<Vec<_>>()
        .join("  ")
}

/// Port of TLC's `tlc2.pprint` (MIT License, Copyright (c) Microsoft Corporation)
mod pprint {
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum K {
        Constant,
        Set,
        Sequence,
        Record,
        RecordPair,
        Function,
        FunctionPair,
        Subset,
    }

    struct Node {
        k: K,
        first: usize,
        last: usize,
        children: Vec<Node>,
    }

    impl Node {
        fn value(&self, s: &[char]) -> String {
            s[self.first..=self.last].iter().collect()
        }
        fn len(&self) -> usize {
            self.last + 1 - self.first
        }
    }

    pub fn mypp(v: &str, width: usize) -> String {
        let s: Vec<char> = v.chars().collect();
        if s.is_empty() {
            return v.to_string();
        }
        let Some(tree) = parse(&s, 0) else {
            return v.to_string();
        };
        if tree.last + 1 != s.len() {
            return v.to_string();
        }
        format(&s, &tree, width as isize, 0, "")
    }

    fn at(s: &[char], i: usize) -> Option<char> {
        s.get(i).copied()
    }

    fn skip_ws(s: &[char], mut i: usize) -> Option<usize> {
        while at(s, i)?.is_whitespace() {
            i += 1;
        }
        Some(i)
    }

    fn starts(s: &[char], i: usize, p: &str) -> bool {
        let p: Vec<char> = p.chars().collect();
        s.len() >= i + p.len() && s[i..i + p.len()] == p[..]
    }

    fn parse(s: &[char], i: usize) -> Option<Node> {
        let i = skip_ws(s, i)?;
        match at(s, i)? {
            '{' => list(s, i, K::Set, 1, '}', ","),
            '<' => {
                if !starts(s, i, "<<") {
                    return None;
                }
                let mut n = list(s, i, K::Sequence, 2, '>', ",")?;
                if at(s, n.last + 1) != Some('>') {
                    return None;
                }
                n.last += 1;
                Some(n)
            }
            '[' => list(s, i, K::Record, 1, ']', ","),
            '(' => list(s, i, K::Function, 1, ')', "@@"),
            _ if starts(s, i, "SUBSET") => {
                let j = skip_ws(s, i + 6)?;
                let e = parse(s, j)?;
                Some(Node {
                    k: K::Subset,
                    first: i,
                    last: e.last,
                    children: vec![e],
                })
            }
            _ => constant(s, i),
        }
    }

    fn list(s: &[char], i: usize, k: K, open: usize, close: char, sep: &str) -> Option<Node> {
        let mut last = skip_ws(s, i + open)?;
        let mut children = Vec::new();
        while at(s, last)? != close {
            let e = match k {
                K::Record => pair(s, last, K::RecordPair, "|->")?,
                K::Function => pair(s, last, K::FunctionPair, ":>")?,
                _ => parse(s, last)?,
            };
            last = skip_ws(s, e.last + 1)?;
            if starts(s, last, sep) {
                last += sep.chars().count();
            }
            last = skip_ws(s, last)?;
            children.push(e);
        }
        Some(Node {
            k,
            first: i,
            last,
            children,
        })
    }

    fn pair(s: &[char], i: usize, k: K, div: &str) -> Option<Node> {
        let a = parse(s, i)?;
        let mut last = skip_ws(s, a.last + 1)?;
        if !starts(s, last, div) {
            return None;
        }
        last = skip_ws(s, last + div.chars().count())?;
        let b = parse(s, last)?;
        Some(Node {
            k,
            first: i,
            last: b.last,
            children: vec![a, b],
        })
    }

    fn constant(s: &[char], i: usize) -> Option<Node> {
        let first = skip_ws(s, i)?;
        let mut last = first;
        let node = |last| {
            Some(Node {
                k: K::Constant,
                first,
                last,
                children: Vec::new(),
            })
        };
        if at(s, first)? == '"' {
            loop {
                last += 1;
                if at(s, last)? == '"' {
                    break;
                }
            }
            return node(last);
        }
        if at(s, last)?.is_ascii_digit()
            && let Some(n) = interval(s, first)
        {
            return Some(n);
        }
        if at(s, last)? == '-' {
            last += 1;
            while at(s, last)?.is_ascii_digit() {
                last += 1;
                if last == s.len() {
                    break;
                }
            }
            return node(last - 1);
        }
        if at(s, last)?.is_alphanumeric() {
            while at(s, last)?.is_alphanumeric() {
                last += 1;
                if last == s.len() {
                    break;
                }
            }
            return node(last - 1);
        }
        None
    }

    fn interval(s: &[char], first: usize) -> Option<Node> {
        let mut last = first;
        if !at(s, last)?.is_ascii_digit() {
            return None;
        }
        while last < s.len() && s[last].is_ascii_digit() {
            last += 1;
        }
        if !starts(s, last, "..") {
            return None;
        }
        last += 2;
        if !at(s, last)?.is_ascii_digit() {
            return None;
        }
        while at(s, last)?.is_ascii_digit() {
            last += 1;
            if last == s.len() {
                break;
            }
        }
        Some(Node {
            k: K::Constant,
            first,
            last: last - 1,
            children: Vec::new(),
        })
    }

    fn format(s: &[char], v: &Node, width: isize, trailer: isize, pad: &str) -> String {
        if v.len() as isize <= width - trailer {
            return v.value(s);
        }
        match v.k {
            K::Constant | K::RecordPair | K::FunctionPair => v.value(s),
            K::Set => simple(s, v, width, trailer, pad, "{ ", " }", "  ", ","),
            K::Sequence => simple(s, v, width, trailer, pad, "<< ", " >>", "   ", ","),
            K::Subset => simple(s, v, width, trailer, pad, "SUBSET ", " ", " ", ","),
            K::Function => pairs(
                s,
                v,
                width,
                trailer,
                pad,
                ("( ", " )", "  ", " @@", " :>", "    "),
            ),
            K::Record => pairs(
                s,
                v,
                width,
                trailer,
                pad,
                ("[ ", " ]", "  ", ",", " |->", "    "),
            ),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn simple(
        s: &[char],
        v: &Node,
        width: isize,
        trailer: isize,
        pad: &str,
        open: &str,
        close: &str,
        ipad: &str,
        sep: &str,
    ) -> String {
        let width = width - open.len().max(ipad.len()) as isize;
        let trailer = trailer + close.len() as isize;
        let pad = format!("{pad}{ipad}");
        let mut o = String::from(open);
        let n = v.children.len();
        for (i, c) in v.children.iter().enumerate() {
            if i + 1 < n {
                o += &format(s, c, width, sep.len() as isize, &pad);
                o += sep;
                o.push('\n');
                o += &pad;
            } else {
                o += &format(s, c, width, trailer, &pad);
            }
        }
        o + close
    }

    fn pairs(
        s: &[char],
        v: &Node,
        width: isize,
        trailer: isize,
        pad: &str,
        (open, close, ipad, sep, div, divpad): (&str, &str, &str, &str, &str, &str),
    ) -> String {
        let width = width - open.len().max(ipad.len()) as isize;
        let trailer = trailer + close.len() as isize;
        let pad = format!("{pad}{ipad}");
        let dp = format!("{pad}{divpad}");
        let (sepl, divl, dpl) = (
            sep.len() as isize,
            div.len() as isize,
            divpad.len() as isize,
        );
        let mut o = String::from(open);
        let n = v.children.len();
        for (i, p) in v.children.iter().enumerate() {
            let (a, b) = (&p.children[0], &p.children[1]);
            let (al, bl) = (a.len() as isize, b.len() as isize);
            if i + 1 < n {
                if al + divl + 1 + bl + sepl <= width {
                    o += &format!("{}{div} {}{sep}\n{pad}", a.value(s), b.value(s));
                } else if al + divl <= width {
                    o += &format!(
                        "{}{div}\n{dp}{}{sep}\n{pad}",
                        a.value(s),
                        format(s, b, width - dpl, sepl, &dp)
                    );
                } else {
                    o += &format!(
                        "{}{div}\n{dp}{}{sep}\n{pad}",
                        format(s, a, width, trailer + divl, &pad),
                        format(s, b, width - dpl, sepl, &dp)
                    );
                }
            } else if al + divl + 1 + bl <= width - trailer {
                o += &format!("{}{div} {}", a.value(s), b.value(s));
            } else if al + divl <= width {
                o += &format!(
                    "{}{div}\n{dp}{}",
                    a.value(s),
                    format(s, b, width - dpl, trailer, &dp)
                );
            } else {
                o += &format!(
                    "{}{div}\n{dp}{}",
                    format(s, a, width, trailer + divl, &pad),
                    format(s, b, width - dpl, trailer, &dp)
                );
            }
        }
        o + close
    }
}

/// CSVWrite produces one formatted line, including the terminating newline
pub fn csv_write(template: &str, v: &Value, b: Budget<'_>) -> R<String> {
    let Some(xs) = v.tuple_items(b)? else {
        return Err(argument(Position::Only, "CSVWrite", "sequence", v, b));
    };
    // toTuple creates a separate array in index order but shares the nested values
    for item in xs.iter() {
        item.deep_normalize(b)?;
    }
    let params = b.try_collect(xs.iter().map(|v| v.to_tla_string(b)))?;
    let mut line = java_format(template, &params)?;
    line.push_str(LINE_END);
    Ok(line)
}

/// CSVWriteRecord produces an optional header and a line of TLC values
pub fn csv_write_record(v: &Value, delim: &str, headers: bool, b: Budget<'_>) -> R<String> {
    let v = materialized(v, b)?;
    let fields = record_fields(&v, b)?
        .ok_or_else(|| argument(Position::Only, "CSVWriteRecord", "record", &v, b))?;
    v.deep_normalize(b)?;
    let mut out = String::new();
    if headers {
        out.push_str(
            &b.collect(fields.iter().map(|(n, _)| n.as_str()))?
                .join(delim),
        );
        out.push_str(LINE_END)
    }
    out.push_str(
        &b.try_collect(fields.iter().map(|(_, x)| x.to_tla_string(b)))?
            .join(delim),
    );
    out.push_str(LINE_END);
    Ok(out)
}

/// Refuses CSVRead's `rows` records of the columns `names` where TLC's Java builds every
/// row on one shared array of names out of TLC's order of those names: normalizing any row
/// sorts that array in place under the others, whose values then pair with the wrong names
pub fn csv_names_shared(names: &[Atom], rows: usize) -> R<()> {
    if rows < 2 || names.is_sorted() {
        return Ok(());
    }
    Err(Fault::unsupported(format!(
        "CSVRead of {rows} lines whose columns are not in TLC's order of their names, which TLC's Java reads into rows sharing one array of names that normalizing any row reorders under the others"
    )))
}

/// CSVRead consumes supplied file contents, with None for a missing file
pub fn csv_read(
    columns: &Value,
    delim: &str,
    text: Option<&str>,
    i: &Interner,
    b: Budget<'_>,
) -> R<Value> {
    let Some(cols) = columns.tuple_items(b)? else {
        return Err(argument(Position::Only, "CSVRead", "sequence", columns, b));
    };
    let Some(text) = text else {
        return Ok(Value::empty_seq());
    };
    let names = b.try_collect(cols.iter().map(|c| match c {
        Value::Str(n) => Ok(n.clone()),
        _ => Err(Method::CsvRead.cast(c)),
    }))?;
    let lines = java_lines(text);
    csv_names_shared(&names, lines.len())?;
    let mut out = Vec::new();
    for line in lines {
        b.tick()?;
        let vals = java_split(line, delim)?;
        if vals.len() != names.len() {
            return Err(Fault::unsupported("CSVRead produced a malformed record"));
        }
        b.push(
            &mut out,
            Value::insertion_record(
                b.collect(
                    names
                        .iter()
                        .cloned()
                        .zip(vals.iter().map(|v| Value::Str(i.atom(v)))),
                )?,
                b,
            )?,
        )?;
    }
    Ok(Value::tuple(b.items(out)?))
}
/// The length Java's UTF-8 decoder (`String.decodeUTF8_UTF16`) reports in the
/// MalformedInputException for the first malformed sequence of `b`, which is not valid
/// UTF-8: the whole sequence where all its bytes are there, else 1, or 2 for a three-byte
/// sequence cut short whose second byte is already wrong
pub fn java_malformed_len(b: &[u8]) -> usize {
    let cont = |x: u8| x & 0xc0 == 0x80;
    let mut i = 0;
    while i < b.len() {
        let b1 = b[i];
        let rest = &b[i + 1..];
        match b1 {
            0x00..=0x7f => i += 1,
            0xc2..=0xdf => match rest.first() {
                Some(&b2) if cont(b2) => i += 2,
                _ => return 1,
            },
            0xe0..=0xef => {
                // overlong forms start E0 80..9F
                let bad2 = |b2: u8| (b1 == 0xe0 && b2 & 0xe0 == 0x80) || !cont(b2);
                match rest {
                    [b2, b3, ..] => {
                        // a surrogate, ED A0..BF, is malformed too
                        let surrogate = b1 == 0xed && *b2 >= 0xa0;
                        if bad2(*b2) || !cont(*b3) || surrogate {
                            return 3;
                        }
                        i += 3;
                    }
                    [b2] if bad2(*b2) => return 2,
                    _ => return 1,
                }
            }
            0xf0..=0xf7 => match rest {
                [b2, b3, b4, ..] => {
                    let cp = (u32::from(b1 & 0x07) << 18)
                        | (u32::from(b2 & 0x3f) << 12)
                        | (u32::from(b3 & 0x3f) << 6)
                        | u32::from(b4 & 0x3f);
                    if !cont(*b2) || !cont(*b3) || !cont(*b4) || !(0x10000..=0x10ffff).contains(&cp)
                    {
                        return 4;
                    }
                    i += 4;
                }
                _ => return 1,
            },
            _ => return 1,
        }
    }
    1
}

/// The names Java's `StandardOpenOption` has
pub const OPEN_OPTIONS: &[&str] = &[
    "READ",
    "WRITE",
    "APPEND",
    "TRUNCATE_EXISTING",
    "CREATE",
    "CREATE_NEW",
    "DELETE_ON_CLOSE",
    "SPARSE",
    "SYNC",
    "DSYNC",
];

/// The options of IOUtils' TXT format
#[derive(Debug)]
pub struct TxtOptions {
    /// Whether the charset is an ASCII one rather than UTF-8
    pub ascii: bool,
    /// The open options Serialize names, `None` when they are not all strings
    pub open: Option<Vec<String>>,
}

impl TxtOptions {
    /// Whether `text` encodes in the charset as it is, so Java writes or reads it unchanged
    pub fn charset_holds(&self, text: &str) -> bool {
        !self.ascii || text.is_ascii()
    }
}

/// The TXT options of `opts`; `Ok(None)` where TLC reports a Java exception's text or uses a
/// charset warpspec does not reproduce, and an error for another format, whose definition
/// TLC then evaluates and fails on
pub fn txt_options(opts: &Value, op: &str) -> R<Option<TxtOptions>> {
    let Some(fields) = record_fields(opts, Budget::OUTSIDE_EVAL)? else {
        return Ok(None);
    };
    let get = |n: &str| fields.iter().find(|(k, _)| k.as_str() == n).map(|(_, v)| v);
    match get("format") {
        Some(Value::Str(f)) if f.as_str() == "TXT" => {}
        Some(Value::Str(f)) => {
            return Err(Fault::eval(format!(
                "{op} in the {} format, which TLC evaluates as its definition's CHOOSE over an infinite set",
                f.as_str()
            )));
        }
        _ => return Ok(None),
    }
    let ascii = match get("charset") {
        Some(Value::Str(c)) => match c.as_str().to_ascii_uppercase().as_str() {
            "UTF-8" | "UTF8" => false,
            "US-ASCII" | "ASCII" => true,
            _ => return Ok(None),
        },
        _ => return Ok(None),
    };
    let open = match get("openOptions") {
        Some(Value::Seq(xs, _)) => xs
            .iter()
            .map(|x| match x {
                Value::Str(s) => Some(s.as_str().to_string()),
                _ => None,
            })
            .collect(),
        _ => None,
    };
    Ok(Some(TxtOptions { ascii, open }))
}

#[cfg(test)]
mod tests {
    #[test]
    fn malformed_utf8_lengths_match_java() {
        assert_eq!(java_malformed_len(b"ok\xff"), 1);
        assert_eq!(java_malformed_len(b"\xe2\x28\xa1"), 3);
        assert_eq!(java_malformed_len(b"\xe0\x80"), 2);
        assert_eq!(java_malformed_len(b"\xe2\x82"), 1);
        assert_eq!(java_malformed_len(b"\xf4\x90\x80\x80"), 4);
        assert_eq!(java_malformed_len(b"\xed\xa0\x80"), 3);
    }

    #[test]
    fn txt_options_read_the_charset_and_open_options() {
        let i = Interner::default();
        let opts = rec(
            &i,
            vec![
                ("format", s(&i, "TXT")),
                ("charset", s(&i, "us-ascii")),
                ("openOptions", seq(vec![s(&i, "APPEND"), s(&i, "CREATE")])),
            ],
        );
        let t = txt_options(&opts, "Serialize").unwrap().unwrap();
        assert!(t.ascii);
        assert_eq!(
            t.open,
            Some(vec!["APPEND".to_string(), "CREATE".to_string()])
        );
        assert!(t.charset_holds("abc"));
        assert!(!t.charset_holds("é"));
        assert!(OPEN_OPTIONS.contains(&"APPEND"));

        let mixed = rec(
            &i,
            vec![
                ("format", s(&i, "TXT")),
                ("charset", s(&i, "UTF-8")),
                ("openOptions", seq(vec![Value::Int(1)])),
            ],
        );
        let t = txt_options(&mixed, "Serialize").unwrap().unwrap();
        assert!(!t.ascii && t.open.is_none() && t.charset_holds("é"));

        let latin = rec(
            &i,
            vec![("format", s(&i, "TXT")), ("charset", s(&i, "ISO-8859-1"))],
        );
        assert!(txt_options(&latin, "Serialize").unwrap().is_none());
        assert!(
            txt_options(&Value::empty_seq(), "Serialize")
                .unwrap()
                .is_none()
        );
        let bin = rec(&i, vec![("format", s(&i, "BIN"))]);
        assert_eq!(
            eval_msg(txt_options(&bin, "Deserialize")),
            "Deserialize in the BIN format, which TLC evaluates as its definition's CHOOSE over an infinite set"
        );
    }

    use super::*;
    use crate::Dom;

    #[test]
    fn pretty_print_only_formats_complete_sequences() {
        for input in [
            "<function>",
            "<filter>",
            "<<>",
            "<<1>",
            "{<function>}",
            "{<<1>}",
            "<x1>>",
            "<<1>x",
        ] {
            assert_eq!(ppr(input), input);
            assert_eq!(pprint::mypp(input, 4), input);
        }
        assert_eq!(ppr("<<1, 2>>"), "<<1, 2>>");
        assert_eq!(pprint::mypp("<<1, 2>>", 4), "<< 1,\n   2 >>");
    }

    fn s(i: &Interner, x: &str) -> Value {
        Value::Str(i.atom(x))
    }

    fn seq(xs: Vec<Value>) -> Value {
        Value::seq(xs, Budget::OUTSIDE_EVAL).unwrap()
    }

    fn rec(i: &Interner, fs: Vec<(&str, Value)>) -> Value {
        Value::rec(
            fs.into_iter().map(|(n, v)| (i.atom(n), v)).collect(),
            Budget::OUTSIDE_EVAL,
        )
        .unwrap()
    }

    fn eval_msg(r: R<impl std::fmt::Debug>) -> String {
        match r {
            Err(Fault::Eval(m)) => m,
            other => panic!("expected an evaluation error, got {other:?}"),
        }
    }

    /// A record is written in its fields' intern order, which is TLC's, and reads back with
    /// sets as sequences and functions as records
    #[test]
    fn json_round_trips_as_the_json_module_does() {
        let i = Interner::default();
        let v = rec(
            &i,
            vec![
                ("n", Value::Int(3)),
                (
                    "s",
                    Value::set(
                        vec![Value::Int(2), Value::Int(1)],
                        Budget::OUTSIDE_EVAL,
                        true,
                    )
                    .unwrap(),
                ),
                ("t", seq(vec![s(&i, "a\nb"), Value::FALSE])),
                (
                    "f",
                    Value::fun(
                        vec![(Value::Int(2), Value::Int(0))],
                        Dom::Listed,
                        Budget::OUTSIDE_EVAL,
                    )
                    .unwrap(),
                ),
            ],
        );
        let j = to_json(&v, Budget::OUTSIDE_EVAL).unwrap();
        assert_eq!(j, r#"{"n":3,"s":[1,2],"t":["a\nb",false],"f":{"2":0}}"#);
        let back = json_file_value(&j, "d.json", &i, Budget::OUTSIDE_EVAL).unwrap();
        let get = |f: &str| {
            back.apply(&s(&i, f), Budget::OUTSIDE_EVAL)
                .unwrap()
                .unwrap()
        };
        assert_eq!(get("n"), Value::Int(3));
        assert_eq!(get("s"), seq(vec![Value::Int(1), Value::Int(2)]));
        assert_eq!(get("f"), rec(&i, vec![("2", Value::Int(0))]));
        assert_eq!(get("t"), seq(vec![s(&i, "a\nb"), Value::FALSE]));
    }

    #[test]
    fn json_writes_arrays_objects_and_escapes() {
        let i = Interner::default();
        let tup = seq(vec![Value::Int(7), Value::Model(i.atom("m"))]);
        assert_eq!(to_json(&tup, Budget::OUTSIDE_EVAL).unwrap(), r#"[7,"m"]"#);
        assert_eq!(
            to_json_array(&tup, Budget::OUTSIDE_EVAL).unwrap(),
            r#"[7,"m"]"#
        );
        // a tuple as an object is keyed by its 0-based positions
        assert_eq!(
            to_json_object(&tup, Budget::OUTSIDE_EVAL).unwrap(),
            r#"{"0":7,"1":"m"}"#
        );
        let f = Value::fun(
            vec![
                (Value::Int(3), s(&i, "q\"\u{1}\u{2028}")),
                (Value::Int(5), Value::TRUE),
            ],
            Dom::Listed,
            Budget::OUTSIDE_EVAL,
        )
        .unwrap();
        assert_eq!(
            to_json_array(&f, Budget::OUTSIDE_EVAL).unwrap(),
            r#"{"3":"q\"\u0001\u2028","5":true}"#
        );
        let r = rec(&i, vec![("a", Value::Int(1))]);
        assert_eq!(
            eval_msg(to_json_array(&r, Budget::OUTSIDE_EVAL)),
            "ToJsonArray of [a |-> 1]"
        );
        assert_eq!(
            eval_msg(to_json_object(&Value::Int(1), Budget::OUTSIDE_EVAL)),
            "1 as a JSON object"
        );
    }

    #[test]
    fn json_files_write_and_read_as_the_json_module_does() {
        let i = Interner::default();
        let xs = seq(vec![
            rec(&i, vec![("k", Value::Int(1))]),
            seq(vec![Value::Int(2)]),
        ]);
        assert_eq!(
            nd_json_file_text(&xs, Budget::OUTSIDE_EVAL).unwrap(),
            "{\"k\":1}\n[2]\n"
        );
        assert_eq!(
            json_file_text(&xs, Budget::OUTSIDE_EVAL).unwrap(),
            r#"[{"k":1},[2]]"#
        );
        let set = Value::set(vec![Value::Int(1)], Budget::OUTSIDE_EVAL, true).unwrap();
        assert!(matches!(
            json_file_text(&set, Budget::OUTSIDE_EVAL),
            Err(Fault::Module(_))
        ));
        assert!(matches!(
            nd_json_file_text(&set, Budget::OUTSIDE_EVAL),
            Err(Fault::Module(_))
        ));

        let back = nd_json_file_value(
            "{\"k\":1}\n\n  [2, 4294967297]  \r\n",
            "p",
            &i,
            Budget::OUTSIDE_EVAL,
        )
        .unwrap();
        assert_eq!(
            back,
            seq(vec![
                rec(&i, vec![("k", Value::Int(1))]),
                seq(vec![Value::Int(2), Value::Int(1)]),
            ])
        );
        // lenient Gson reads `nope` as the string "nope", so tier 0 refuses it
        match nd_json_file_value("1\nnope\n", "p", &i, Budget::OUTSIDE_EVAL) {
            Err(Fault::Unsupported(m)) => assert!(m.starts_with("reading p at line 2, "), "{m}"),
            other => panic!("expected a refusal, got {other:?}"),
        }
        assert_eq!(
            eval_msg(json_file_value("null", "p", &i, Budget::OUTSIDE_EVAL)),
            "JSON null has no TLA+ value"
        );
        for text in ["{}", r#"{"nested":[{}]}"#] {
            assert!(matches!(
                json_file_value(text, "p", &i, Budget::OUTSIDE_EVAL),
                Err(Fault::Unsupported(_))
            ));
        }
        assert!(matches!(
            nd_json_file_value("1\n{}\n", "p", &i, Budget::OUTSIDE_EVAL),
            Err(Fault::Unsupported(_))
        ));
    }

    #[test]
    fn java_format_takes_positional_and_sequential_strings() {
        let ps = vec!["{1, 2}".to_string(), "10".to_string()];
        assert_eq!(java_format("%1$s#%2$s", &ps).unwrap(), "{1, 2}#10");
        assert_eq!(java_format("%s,%s 100%%", &ps).unwrap(), "{1, 2},10 100%");
        assert_eq!(
            eval_msg(java_format("%d", &ps)),
            "CSVWrite: d != java.lang.String"
        );
        assert_eq!(
            java_format("[%-4s|%3S|%<s]", &ps).unwrap(),
            "[{1, 2}| 10|10]"
        );
        assert_eq!(
            java_format("%2$h %h %B %1$.2s", &ps).unwrap(),
            "61f d4ab1315 TRUE {1"
        );
        assert_eq!(eval_msg(java_format("%-s", &ps)), "CSVWrite: %-s");
        assert_eq!(
            eval_msg(java_format("%3$s", &ps)),
            "CSVWrite: Format specifier '%3$s'"
        );
        assert!(matches!(
            java_format("%9999999s", &ps),
            Err(Fault::Unsupported(_))
        ));
    }

    #[test]
    fn csv_lines_and_fields_split_as_java_does() {
        assert_eq!(java_lines("a\r\nb\rc\n\nd\n"), vec!["a", "b", "c", "", "d"]);
        assert!(java_lines("").is_empty());
        assert_eq!(java_split("a#b##", "#").unwrap(), vec!["a", "b"]);
        assert_eq!(java_split("#a", "#").unwrap(), vec!["", "a"]);
        assert_eq!(java_split("", "#").unwrap(), vec![""]);
        assert!(java_split("##", "#").unwrap().is_empty());
        assert!(matches!(java_split("a|b", "|"), Err(Fault::Unsupported(_))));
    }

    #[test]
    fn doubles_parse_as_java_does() {
        let p = |s: &str| java_parse_double(s).map(|r| r.unwrap());
        assert_eq!(p(" 0.05 "), Some(0.05));
        assert_eq!(p("-1e2d"), Some(-100.0));
        assert_eq!(p("0x1.8p1"), Some(3.0));
        assert_eq!(p("0x1p2147483648"), Some(f64::INFINITY));
        assert_eq!(p("0x1p-2147483649"), Some(0.0));
        assert_eq!(p("0x1p99999999999"), Some(f64::INFINITY));
        assert_eq!(p("0x1p-99999999999"), Some(0.0));
        assert_eq!(p("-0x1p+999999999999"), Some(f64::NEG_INFINITY));
        assert_eq!(p("0x0p999999999999"), Some(0.0));
        assert_eq!(p("0x1p999999999999x"), None);
        assert_eq!(p("-Infinity"), Some(f64::NEG_INFINITY));
        assert!(p("NaN").unwrap().is_nan());
        assert_eq!(p("inf"), None);
        assert_eq!(p("1,5"), None);
        assert!(matches!(
            java_parse_double("0x1.00000000000001p0"),
            Some(Err(Fault::Unsupported(_)))
        ));
    }
    #[test]
    fn chi_square_decides_as_commons_math() {
        let i = Interner::default();
        let ints = |xs: &[i64]| seq(xs.iter().map(|&x| Value::Int(x)).collect());
        let even = ints(&[10, 10]);
        assert_eq!(
            chi_square(&even, &even, "0.05", Budget::OUTSIDE_EVAL).unwrap(),
            Value::TRUE
        );
        // a statistic of 20 on one degree of freedom has a p-value near 7.7e-6
        assert_eq!(
            chi_square(&even, &ints(&[20, 0]), "0.05", Budget::OUTSIDE_EVAL).unwrap(),
            Value::FALSE
        );
        // the expected counts are rescaled to the observed total
        assert_eq!(
            chi_square(
                &ints(&[1, 1]),
                &ints(&[50, 52]),
                "0.05",
                Budget::OUTSIDE_EVAL
            )
            .unwrap(),
            Value::TRUE
        );
        // every observed count 0 gives a NaN p-value, which never rejects
        assert_eq!(
            chi_square(&even, &ints(&[0, 0]), "0.05", Budget::OUTSIDE_EVAL).unwrap(),
            Value::TRUE
        );
        // records pair in their stored order
        let r = rec(&i, vec![("a", Value::Int(20)), ("b", Value::Int(0))]);
        assert_eq!(
            chi_square(&even, &r, "0.05", Budget::OUTSIDE_EVAL).unwrap(),
            Value::FALSE
        );
        assert_eq!(
            eval_msg(chi_square(&even, &even, "0.6", Budget::OUTSIDE_EVAL)),
            "ChiSquare: the significance 0.6 is outside (0, 0.5]"
        );
        assert_eq!(
            eval_msg(chi_square(&even, &even, "x", Budget::OUTSIDE_EVAL)),
            "Attempted to apply the operator overridden by the Java method\npublic static tlc2.value.impl.Value tlc2.overrides.Statistics.chiSquare(tlc2.value.impl.Value,tlc2.value.impl.Value,tlc2.value.impl.Value),\nbut it produced the following error:\nFor input string: \"x\""
        );
        assert_eq!(
            eval_msg(chi_square(
                &ints(&[1]),
                &ints(&[1]),
                "0.05",
                Budget::OUTSIDE_EVAL
            )),
            "ChiSquare: 1 expected counts, fewer than 2"
        );
        assert!(matches!(
            chi_square(&Value::Int(1), &even, "0.05", Budget::OUTSIDE_EVAL),
            Err(Fault::Module(_))
        ));
        assert!(
            (regularized_gamma_p(1.0, 1.0).expect("the series converges")
                - (1.0 - (-1.0f64).exp()))
            .abs()
                < 1e-14
        );
        assert!((ln_gamma(5.0) - 24f64.ln()).abs() < 1e-13);
    }

    #[test]
    fn svg_elements_print_with_their_children() {
        let i = Interner::default();
        let elem = |name: &str, attrs: Value, text: &str, children: Value| {
            rec(
                &i,
                vec![
                    ("name", s(&i, name)),
                    ("attrs", attrs),
                    ("innerText", s(&i, text)),
                    ("children", children),
                ],
            )
        };
        let circle = elem(
            "circle",
            rec(&i, vec![("cx", s(&i, "1")), ("stroke_width", s(&i, "2"))]),
            "a<<b>>",
            Value::empty_seq(),
        );
        let g = elem("g", Value::empty_seq(), "", seq(vec![circle.clone()]));
        assert_eq!(
            svg_elem(&g, Budget::OUTSIDE_EVAL).unwrap(),
            "<g><circle cx='1' stroke-width='2'>a&lt;&lt;b&gt;&gt;</circle></g>"
        );
        let bad = elem(
            "g",
            rec(&i, vec![("cx", Value::Int(1))]),
            "",
            Value::empty_seq(),
        );
        assert_eq!(
            eval_msg(svg_elem(&bad, Budget::OUTSIDE_EVAL)),
            "SVGElemToString: the attribute cx is 1, not a string"
        );
        assert_eq!(
            eval_msg(svg_elem(&Value::Int(3), Budget::OUTSIDE_EVAL)),
            "SVGElemToString: an SVG element must be a record, not 3"
        );
    }

    #[test]
    fn svg_points_follow_java_int_arithmetic() {
        let i = Interner::default();
        let n = Value::Int;
        assert_eq!(
            ring_node(
                [&n(0), &n(0), &n(10), &n(1), &n(4)],
                &i,
                Budget::OUTSIDE_EVAL
            )
            .unwrap(),
            rec(&i, vec![("x", n(0)), ("y", n(10))])
        );
        assert_eq!(
            ring_node(
                [&n(5), &n(5), &n(10), &n(2), &n(4)],
                &i,
                Budget::OUTSIDE_EVAL
            )
            .unwrap(),
            rec(&i, vec![("x", n(-5)), ("y", n(5))])
        );
        let from = rec(&i, vec![("x", n(0)), ("y", n(0))]);
        let to = rec(&i, vec![("x", n(10)), ("y", n(-21))]);
        assert_eq!(
            point_on_line(&from, &to, &n(2), &i, Budget::OUTSIDE_EVAL).unwrap(),
            rec(&i, vec![("x", n(5)), ("y", n(-10))])
        );
        assert_eq!(
            eval_msg(point_on_line(&n(1), &to, &n(2), &i, Budget::OUTSIDE_EVAL)),
            "Attempted to apply the operator overridden by the Java method\npublic static tlc2.value.impl.Value tlc2.overrides.SVG.pointOnLine(tlc2.value.impl.RecordValue,tlc2.value.impl.RecordValue,tlc2.value.impl.IntValue) throws java.lang.Exception,\nbut it produced the following error:\nCannot cast tlc2.value.impl.IntValue to tlc2.value.impl.RecordValue"
        );
        assert_eq!(
            eval_msg(ring_node(
                [&n(1 << 40), &n(0), &n(1), &n(1), &n(1)],
                &i,
                Budget::OUTSIDE_EVAL
            )),
            "NodeOfRingNetwork of 1099511627776, past TLC's integers"
        );
    }
}
