//! The pure parts of the CommunityModules operators TLC implements in Java: Json's text,
//! CSV's lines and `String.format`, IOUtils' TXT options, Statistics' ChiSquare and SVG's
//! elements and points, computed as the generator's `const_eval` computes them
//!
//! Nothing here reads or writes a file, starts a process or reads the environment: the
//! callers do that and hand these the text or value. A record's stored order is TLC's order
//! of its fields, so a record is printed, written and paired in that order; a caller refuses
//! a record a Java operator builds whose order TLC would not keep

use std::fmt::Write as _;

use crate::error::{Fault, R};
use crate::eval::concrete_function;
use crate::value::{Atom, Budget, Interner, Value};
use warpspec_value::RecordForm;

/// Java's `String.format(template, params)` for the string parameters CSVWrite passes:
/// `%[index$][flags][width][.precision]conversion`, where `index` is a position or `<` for
/// the last one used. A string takes `s`, `b` (true) and `h` (its hash in hex), each
/// upper-cased as `S`, `B` and `H`, with only the `-` flag; `%%` and `%n` take none. Any
/// other conversion, or a flag a string cannot take, fails with the message Java's does,
/// naming CSVWrite, which a caller for another operator replaces
pub(crate) fn java_format(template: &str, params: &[String]) -> R<String> {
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
                    out.push_str(if cfg!(windows) { "\r\n" } else { "\n" });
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
pub(crate) fn java_lines(text: &str) -> Vec<&str> {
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
pub(crate) fn java_split(line: &str, delim: &str) -> R<Vec<String>> {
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

/// The length Java's UTF-8 decoder (`String.decodeUTF8_UTF16`) reports in the
/// MalformedInputException for the first malformed sequence of `b`, which is not valid
/// UTF-8: the whole sequence where all its bytes are there, else 1, or 2 for a three-byte
/// sequence cut short whose second byte is already wrong
pub(crate) fn java_malformed_len(b: &[u8]) -> usize {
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

/// `s` as Java's `Double.parseDouble` reads it: `None` for what Java rejects, and a refusal
/// for a hexadecimal form too long to round as Java does
pub(crate) fn java_parse_double(s: &str) -> Option<R<f64>> {
    // Java trims every character up to the space
    let t = s.trim_matches(|c: char| c <= ' ');
    let (neg, body) = match t.as_bytes().first() {
        Some(b'-') => (true, &t[1..]),
        Some(b'+') => (false, &t[1..]),
        _ => (false, t),
    };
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
        let exp = exp.strip_prefix('+').unwrap_or(exp);
        if exp.trim_start_matches('-').is_empty()
            || !exp
                .trim_start_matches('-')
                .bytes()
                .all(|b| b.is_ascii_digit())
            || exp.matches('-').count() > 1
        {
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
        let e: i32 = exp.parse().ok()?;
        let e = e.checked_sub(4 * frac.len() as i32)?;
        return Some(Ok(sign(m as f64 * 2f64.powi(e))));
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

/// The names Java's `StandardOpenOption` has
pub(crate) const OPEN_OPTIONS: &[&str] = &[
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
pub(crate) struct TxtOptions {
    /// Whether the charset is an ASCII one rather than UTF-8
    pub(crate) ascii: bool,
    /// The open options Serialize names, `None` when they are not all strings
    pub(crate) open: Option<Vec<String>>,
}

impl TxtOptions {
    /// Whether `text` encodes in the charset as it is, so Java writes or reads it unchanged
    pub(crate) fn charset_holds(&self, text: &str) -> bool {
        !self.ascii || text.is_ascii()
    }
}

/// The TXT options of `opts`; `Ok(None)` where TLC reports a Java exception's text or uses a
/// charset warpspec does not reproduce, and an error for another format, whose definition
/// TLC then evaluates and fails on
pub(crate) fn txt_options(opts: &Value, op: &str) -> R<Option<TxtOptions>> {
    let Some(fields) = record_fields(opts) else {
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

/// The fields of `v` when TLC can take it as a record: a record, or `<<>>` as the empty one
fn record_fields(v: &Value) -> Option<&[(Atom, Value)]> {
    match v {
        Value::Rec(fs, _) => Some(fs),
        Value::Seq(xs, _) if xs.is_empty() => Some(&[]),
        _ => None,
    }
}

/// Field `f` of record fields `fs`
fn field<'a>(fs: &'a [(Atom, Value)], f: &str) -> Option<&'a Value> {
    fs.iter().find(|(a, _)| a.as_str() == f).map(|(_, v)| v)
}

/// Json's ToJson: `v` as the Json module's `getNode` converts it, records and functions as
/// objects (a function on 1..n as an array), sequences and sets as arrays, model values as
/// strings, written compactly as Gson writes it
pub(crate) fn to_json(v: &Value, budget: Budget<'_>) -> R<String> {
    let mut o = String::new();
    write_json(&mut o, v, budget)?;
    Ok(o)
}

/// Json's ToJsonArray: a sequence or set as an array, and a function that is not a sequence
/// as an object, as `getArrayNode` falls back to; a record it cannot convert
pub(crate) fn to_json_array(v: &Value, budget: Budget<'_>) -> R<String> {
    let mut o = String::new();
    match v {
        Value::Seq(xs, _) => write_json_array(&mut o, xs, budget)?,
        Value::Set(_) | Value::Lazy(_) => write_json_array(&mut o, &v.members(budget)?, budget)?,
        Value::Fun(..) | Value::Rec(_, RecordForm::Function) => {
            write_json_object(&mut o, v, budget)?
        }
        Value::LazyFun(_) => return to_json_array(concrete_function(v, budget)?.as_ref(), budget),
        _ => return Err(Fault::eval(format!("ToJsonArray of {v}"))),
    }
    Ok(o)
}

/// Json's ToJsonObject: a record or function as an object
pub(crate) fn to_json_object(v: &Value, budget: Budget<'_>) -> R<String> {
    let mut o = String::new();
    write_json_object(&mut o, v, budget)?;
    Ok(o)
}

/// The text JsonSerialize writes for `v`, which must be a sequence or record
pub(crate) fn json_file_text(v: &Value, budget: Budget<'_>) -> R<String> {
    if !matches!(v, Value::Seq(..) | Value::Rec(..)) {
        return Err(Fault::eval(format!(
            "JsonSerialize of {v}, which is not a sequence or record"
        )));
    }
    to_json(v, budget)
}

/// The text ndJsonSerialize writes for sequence `v`: each element's JSON on a line of its own
pub(crate) fn nd_json_file_text(v: &Value, budget: Budget<'_>) -> R<String> {
    let Value::Seq(xs, _) = v else {
        return Err(Fault::eval(format!(
            "ndJsonSerialize of {v}, which is not a sequence"
        )));
    };
    let mut text = String::new();
    for x in xs.iter() {
        text.push_str(&to_json(x, budget)?);
        text.push('\n');
    }
    Ok(text)
}

/// The value JsonDeserialize reads from the text of the file at `path`, which an error names
pub(crate) fn json_file_value(
    text: &str,
    path: &str,
    interner: &Interner,
    budget: Budget<'_>,
) -> R<Value> {
    if text.starts_with('\u{feff}') {
        return Err(Fault::unsupported(format!(
            "JsonDeserialize of {path}, which starts with a byte order mark Gson reads past in a way the interpreter does not reproduce"
        )));
    }
    let j: serde_json::Value = serde_json::from_str(text).map_err(|e| unparsed(path, e))?;
    from_json(&j, interner, budget)
}

/// Gson parses leniently, so it reads much that strict JSON rejects (unquoted keys, single
/// quotes, comments); which of those it reads is past what tier 0 reproduces
fn unparsed(path: &str, e: serde_json::Error) -> Fault {
    Fault::unsupported(format!(
        "reading {path}, which is not strict JSON ({e}), and which Gson's lenient parser may read"
    ))
}

/// The sequence ndJsonDeserialize reads from the text of the file at `path`, one value for
/// each line that is not blank
pub(crate) fn nd_json_file_value(
    text: &str,
    path: &str,
    interner: &Interner,
    budget: Budget<'_>,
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
        let j: serde_json::Value = serde_json::from_str(line)
            .map_err(|e| unparsed(&format!("{path} at line {}", i + 1), e))?;
        out.push(from_json(&j, interner, budget)?);
    }
    Value::seq(out, budget)
}

/// `s` as a JSON string, escaped as Gson escapes it
fn json_string(o: &mut String, s: &str) {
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
}

fn write_json(o: &mut String, v: &Value, budget: Budget<'_>) -> R<()> {
    match v {
        Value::Bool(b) => o.push_str(if *b { "true" } else { "false" }),
        Value::Int(i) => {
            let _ = write!(o, "{i}");
        }
        Value::Str(s) | Value::Model(s) => json_string(o, s.as_str()),
        Value::Seq(xs, _) => write_json_array(o, xs, budget)?,
        Value::Set(_) | Value::Lazy(_) => write_json_array(o, &v.members(budget)?, budget)?,
        Value::Rec(..) | Value::Fun(..) => write_json_object(o, v, budget)?,
        Value::LazyFun(_) => write_json(o, concrete_function(v, budget)?.as_ref(), budget)?,
    }
    Ok(())
}

fn write_json_array(o: &mut String, xs: &[Value], budget: Budget<'_>) -> R<()> {
    o.push('[');
    for (i, x) in xs.iter().enumerate() {
        if i > 0 {
            o.push(',');
        }
        write_json(o, x, budget)?;
    }
    o.push(']');
    Ok(())
}

/// A record or function as a JSON object: a key that is not a string is written as TLC
/// prints it, and a tuple's keys are its 0-based positions, as `getObjectNode` writes them
fn write_json_object(o: &mut String, v: &Value, budget: Budget<'_>) -> R<()> {
    if matches!(v, Value::LazyFun(_)) {
        return write_json(o, concrete_function(v, budget)?.as_ref(), budget);
    }
    let pairs: Vec<(String, &Value)> = match v {
        Value::Rec(fs, _) => fs
            .iter()
            .map(|(a, x)| (a.as_str().to_string(), x))
            .collect(),
        Value::Seq(xs, _) => xs
            .iter()
            .enumerate()
            .map(|(i, x)| (i.to_string(), x))
            .collect(),
        Value::Fun(kv, _) => kv
            .iter()
            .map(|(k, x)| {
                let key = match k {
                    Value::Str(s) => s.as_str().to_string(),
                    k if k.has_opaque_lazy() => k.to_tla_string(budget)?,
                    k => k.to_string(),
                };
                Ok((key, x))
            })
            .collect::<R<Vec<_>>>()?,
        _ => return Err(Fault::eval(format!("{v} as a JSON object"))),
    };
    // Gson's object keeps one value for a key, and which one depends on the Java's order
    // of the function's domain
    let mut keys = std::collections::HashSet::new();
    if let Some((k, _)) = pairs.iter().find(|(k, _)| !keys.insert(k.as_str())) {
        return Err(Fault::unsupported(format!(
            "the JSON object of {v}, which has the key {k:?} twice"
        )));
    }
    o.push('{');
    for (i, (k, x)) in pairs.iter().enumerate() {
        if i > 0 {
            o.push(',');
        }
        json_string(o, k);
        o.push(':');
        write_json(o, x, budget)?;
    }
    o.push('}');
    Ok(())
}

/// A JSON value as the Json module reads it: arrays as sequences, objects as records,
/// numbers as 32-bit integers (see [`gson_int`]). Each key is interned before its value,
/// and an empty object, which TLC holds as the empty record it prints `[]`, is refused, as
/// the interpreter holds that as `<<>>`
fn from_json(j: &serde_json::Value, interner: &Interner, budget: Budget<'_>) -> R<Value> {
    use serde_json::Value as J;
    Ok(match j {
        J::Array(xs) => Value::seq(
            xs.iter()
                .map(|x| from_json(x, interner, budget))
                .collect::<R<Vec<_>>>()?,
            budget,
        )?,
        J::Object(m) if m.is_empty() => {
            return Err(Fault::unsupported(
                "an empty JSON object, which TLC reads as an empty record that prints unlike <<>>",
            ));
        }
        J::Object(m) => Value::rec(
            m.iter()
                .map(|(k, v)| {
                    let k = interner.atom(k);
                    Ok((k, from_json(v, interner, budget)?))
                })
                .collect::<R<_>>()?,
            budget,
        )?,
        J::Bool(b) => Value::Bool(*b),
        J::String(s) => Value::Str(interner.atom(s)),
        J::Number(n) => Value::Int(gson_int(n)?),
        J::Null => return Err(Fault::eval("JSON null has no TLA+ value")),
    })
}

/// A JSON integer as Gson's `getAsInt` reads it, narrowed to its low 32 bits. Gson reads
/// any other number exactly as a decimal, whose integer part this cannot recover from the
/// double it was parsed into, so those are refused
fn gson_int(n: &serde_json::Number) -> R<i64> {
    if let Some(i) = n.as_i64() {
        return Ok(i64::from(i as i32));
    }
    if let Some(u) = n.as_u64() {
        return Ok(i64::from(u as u32 as i32));
    }
    Err(Fault::unsupported(format!(
        "the JSON number {n}, which Gson narrows from its exact decimal value"
    )))
}

/// Statistics' ChiSquare as Apache Commons Math's `ChiSquareTest.chiSquareTest(expected,
/// observed, alpha)` decides it, negated: TRUE when the test does not reject that the
/// observed counts follow the expected ones at significance `alpha`. The counts pair up in
/// the order of their functions' domains, a record's in its stored order, which is TLC's
pub(crate) fn chi_square(
    expected: &Value,
    actual: &Value,
    alpha: &str,
    budget: Budget<'_>,
) -> R<Value> {
    let bad = |m: String| Fault::eval(format!("ChiSquare: {m}"));
    // the Java pairs the counts by position, each function's in TLC's order of its domain
    let counts = |f: &Value| -> R<Vec<i64>> {
        let values: Vec<Value> = match f {
            Value::Rec(fs, _) => fs.iter().map(|(_, v)| v.clone()).collect(),
            _ => f
                .graph(budget)?
                .ok_or_else(|| bad(format!("{f} is not a function")))?
                .into_iter()
                .map(|(_, v)| v)
                .collect(),
        };
        values
            .into_iter()
            .map(|v| match v {
                Value::Int(i) => Ok(i),
                v => Err(bad(format!("the count {v} is no integer"))),
            })
            .collect()
    };
    let (e, o) = (counts(expected)?, counts(actual)?);
    let alpha = java_parse_double(alpha)
        .ok_or_else(|| bad(format!("the significance \"{alpha}\" is not a number")))??;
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

/// SVG's SVGElemToString: the element's tag with its attributes in TLC's order of their
/// names, its escaped inner text and its children. Java casts each element to RecordValue
pub(crate) fn svg_elem(
    e: &Value,
    budget: Budget<'_>,
    check_order: &impl Fn(&Value) -> R<()>,
) -> R<String> {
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
    let attrs = concrete_function(get("attrs")?, budget)?;
    check_order(&attrs)?;
    let attrs = record_fields(&attrs)
        .ok_or_else(|| bad(format!("the attributes {attrs} are not a record")))?;
    let mut out = format!("<{name}");
    for (n, v) in attrs {
        let Value::Str(v) = v else {
            return Err(bad(format!(
                "the attribute {} is {v}, not a string",
                n.as_str()
            )));
        };
        let _ = write!(out, " {}='{}'", n.as_str().replace('_', "-"), v.as_str());
    }
    out.push('>');
    out.push_str(
        &string("innerText")?
            .replace("<<", "&lt;&lt;")
            .replace(">>", "&gt;&gt;"),
    );
    let children = concrete_function(get("children")?, budget)?;
    if matches!(children.as_ref(), Value::Rec(cs, _) if cs.len() > 1) {
        check_order(&children)?;
    }
    let children: Vec<&Value> = match children.as_ref() {
        Value::Seq(xs, _) => xs.iter().collect(),
        Value::Rec(cs, _) => cs.iter().map(|(_, v)| v).collect(),
        Value::Fun(kv, _) => kv.iter().map(|(_, v)| v).collect(),
        v => return Err(bad(format!("the children {v} are not a tuple or function"))),
    };
    for c in children {
        out.push_str(&svg_elem(c, budget, check_order)?);
    }
    let _ = write!(out, "</{name}>");
    Ok(out)
}

/// SVG's NodeOfRingNetwork(cx, cy, r, n, m): node `n` of `m` spaced evenly on the circle
/// of radius `r` around (cx, cy), in Java's double arithmetic truncated toward zero as its
/// (int) cast does
pub(crate) fn ring_node(args: [&Value; 5], interner: &Interner, budget: Budget<'_>) -> R<Value> {
    let [cx, cy, r, n, m] = ints("NodeOfRingNetwork", args)?;
    let angle = (2.0 * std::f64::consts::PI / m as f64) * n as f64;
    let x = (cx as f64 + r as f64 * angle.cos()) as i32;
    let y = (cy as f64 + r as f64 * angle.sin()) as i32;
    point(x, y, interner, budget)
}

/// SVG's PointOnLine(from, to, k): `from` moved a `k`th of the way to `to`
pub(crate) fn point_on_line(
    from: &Value,
    to: &Value,
    k: &Value,
    interner: &Interner,
    budget: Budget<'_>,
) -> R<Value> {
    let at = |p: &Value, f: &str| match p {
        Value::Rec(fs, RecordForm::Record) => match field(fs, f) {
            Some(Value::Int(i)) => int32("PointOnLine", i),
            _ => Err(no_integer(p, f)),
        },
        _ => Err(no_integer(p, f)),
    };
    let [k] = ints("PointOnLine", [k])?;
    let (fx, fy, tx, ty) = (at(from, "x")?, at(from, "y")?, at(to, "x")?, at(to, "y")?);
    // the difference wraps as Java's int subtraction does before it is divided
    let x = (fx as f64 + tx.wrapping_sub(fx) as f64 / k as f64) as i32;
    let y = (fy as f64 + ty.wrapping_sub(fy) as f64 / k as f64) as i32;
    point(x, y, interner, budget)
}

/// PointOnLine's error for point `p`, which has no integer field `f`
fn no_integer(p: &Value, f: &str) -> Fault {
    Fault::eval(format!("PointOnLine of {p}, which has no integer {f}"))
}

/// `[x |-> x, y |-> y]`, interning `x` before `y` as the Java builds it
fn point(x: i32, y: i32, interner: &Interner, budget: Budget<'_>) -> R<Value> {
    Value::rec(
        vec![
            (interner.atom("x"), Value::Int(x as i64)),
            (interner.atom("y"), Value::Int(y as i64)),
        ],
        budget,
    )
}

/// `i` as TLC's 32-bit integer
fn int32(op: &str, i: &i64) -> R<i32> {
    i32::try_from(*i).map_err(|_| Fault::eval(format!("{op} of {i}, past TLC's integers")))
}

/// The integers `xs`, as TLC's 32-bit integers
fn ints<const N: usize>(op: &str, xs: [&Value; N]) -> R<[i32; N]> {
    let mut out = [0; N];
    for (o, x) in out.iter_mut().zip(xs) {
        *o = match x {
            Value::Int(i) => int32(op, i)?,
            _ => return Err(Fault::eval(format!("{op} of {x}, which is no integer"))),
        };
    }
    Ok(out)
}

/// Value text `v` formatted to 80 columns as TLC's `Values.ppr` (`tlc2.pprint.PrettyPrint.mypp`)
pub(crate) fn ppr(v: &str) -> String {
    pprint::mypp(v, 80)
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

    pub(crate) fn mypp(v: &str, width: usize) -> String {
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::value::Dom;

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
        assert_eq!(
            eval_msg(json_file_text(&set, Budget::OUTSIDE_EVAL)),
            "JsonSerialize of {1}, which is not a sequence or record"
        );
        assert_eq!(
            eval_msg(nd_json_file_text(&set, Budget::OUTSIDE_EVAL)),
            "ndJsonSerialize of {1}, which is not a sequence"
        );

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
        assert!(matches!(
            json_file_value("{}", "p", &i, Budget::OUTSIDE_EVAL),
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
    fn malformed_utf8_lengths_match_java() {
        assert_eq!(java_malformed_len(b"ok\xff"), 1);
        assert_eq!(java_malformed_len(b"\xe2\x28\xa1"), 3);
        assert_eq!(java_malformed_len(b"\xe0\x80"), 2);
        assert_eq!(java_malformed_len(b"\xe2\x82"), 1);
        assert_eq!(java_malformed_len(b"\xf4\x90\x80\x80"), 4);
        assert_eq!(java_malformed_len(b"\xed\xa0\x80"), 3);
    }

    #[test]
    fn doubles_parse_as_java_does() {
        let p = |s: &str| java_parse_double(s).map(|r| r.unwrap());
        assert_eq!(p(" 0.05 "), Some(0.05));
        assert_eq!(p("-1e2d"), Some(-100.0));
        assert_eq!(p("0x1.8p1"), Some(3.0));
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
            "ChiSquare: the significance \"x\" is not a number"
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
        assert_eq!(
            eval_msg(chi_square(
                &Value::Int(1),
                &even,
                "0.05",
                Budget::OUTSIDE_EVAL
            )),
            "ChiSquare: 1 is not a function"
        );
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
        let svg_elem = |e: &Value| svg_elem(e, Budget::OUTSIDE_EVAL, &|_| Ok(()));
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
            svg_elem(&g).unwrap(),
            "<g><circle cx='1' stroke-width='2'>a&lt;&lt;b&gt;&gt;</circle></g>"
        );
        let bad = elem(
            "g",
            rec(&i, vec![("cx", Value::Int(1))]),
            "",
            Value::empty_seq(),
        );
        assert_eq!(
            eval_msg(svg_elem(&bad)),
            "SVGElemToString: the attribute cx is 1, not a string"
        );
        assert_eq!(
            eval_msg(svg_elem(&Value::Int(3))),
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
            "PointOnLine of 1, which has no integer x"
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
