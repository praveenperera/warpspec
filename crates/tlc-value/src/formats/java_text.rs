//! The text Java reads and writes: line ends, splitting, doubles and malformed UTF-8

use warpspec_value::error::{Fault, R};

/// The line end Java's `System.lineSeparator` gives
pub(super) const LINE_END: &str = if cfg!(windows) { "\r\n" } else { "\n" };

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
