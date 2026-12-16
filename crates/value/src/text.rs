//! How TLC writes names and strings: which record field names print bare, and string
//! literals with TLC's escapes

use std::fmt::{self, Write};

/// Whether TLC's `FcnRcdValue.isName` lets `n` print as a bare record field name
pub fn is_name(n: &str) -> bool {
    if n.len() > 3 && (n.starts_with("WF_") || n.starts_with("SF_")) {
        return false;
    }
    let mut letter = false;
    for c in n.chars() {
        // Java tests individual UTF-16 units, so neither surrogate can be a letter
        if c.len_utf16() != 1 {
            return false;
        }
        if c == '_' {
            continue;
        }
        if crate::bmp::is_letter(c as u16) {
            letter = true;
        } else if !crate::bmp::is_digit(c as u16) {
            return false;
        }
    }
    letter
}

/// Writes `s` as a TLA+ string literal with TLC's escapes: quotes, backslashes, `\n`, `\r`,
/// `\t` and `\f`
pub fn write_str_lit(out: &mut impl Write, s: &str) -> fmt::Result {
    out.write_char('"')?;
    for c in s.chars() {
        match c {
            '"' => out.write_str("\\\"")?,
            '\\' => out.write_str("\\\\")?,
            '\n' => out.write_str("\\n")?,
            '\r' => out.write_str("\\r")?,
            '\t' => out.write_str("\\t")?,
            '\x0c' => out.write_str("\\f")?,
            c => out.write_char(c)?,
        }
    }
    out.write_char('"')
}

/// `s` as a TLA+ string literal with TLC's escapes
pub fn str_lit(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    write_str_lit(&mut out, s).expect("writing to a String never fails");
    out
}

#[cfg(test)]
mod tests {
    use super::{is_name, str_lit};

    #[test]
    fn a_surrogate_pair_cannot_supply_a_bmp_letter_or_digit() {
        assert!(is_name("A1"));
        assert!(!is_name("\u{10041}"));
        assert!(!is_name("A\u{10031}"));
    }

    #[test]
    fn names_need_a_letter_and_skip_fairness_prefixes() {
        assert!(is_name("_a1"));
        assert!(!is_name("_1"));
        assert!(!is_name("node-1"));
        assert!(!is_name("WF_x"));
        assert!(is_name("WF_"));
    }

    #[test]
    fn literals_escape_as_tlc_prints_them() {
        assert_eq!(str_lit("a\"b\\c\n\r\t\x0c"), r#""a\"b\\c\n\r\t\f""#);
    }
}
