//! Spec-derived text in the generated Rust source
//!
//! Labels, notes, type descriptions, names, and string and model values all come from the
//! spec or the cfg. They reach the generated file only through these helpers, so no spec can
//! end a comment or a string literal and have the rest of its text compiled, and no
//! text-direction control can reach rustc, which refuses them even inside comments

use std::fmt::Write;

/// Writes `c` as an escape that is valid both in a Rust string literal and in a comment
fn escape(c: char, out: &mut String) {
    match c {
        '\n' => out.push_str("\\n"),
        '\r' => out.push_str("\\r"),
        '\t' => out.push_str("\\t"),
        '\\' => out.push_str("\\\\"),
        '"' => out.push_str("\\\""),
        _ => write!(out, "\\u{{{:x}}}", c as u32).unwrap(),
    }
}

/// `s` for the rest of a `//` or `//!` comment line: printable ASCII stays as it is, and every
/// other character, line breaks and Unicode controls included, becomes its escape
pub fn comment(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for c in s.chars() {
        if (' '..='~').contains(&c) {
            out.push(c);
        } else {
            escape(c, &mut out);
        }
    }
    out
}

/// `s` as a Rust string literal, quotes included: everything outside printable ASCII, and
/// the quote and backslash, is escaped, so the value is exactly `s` and nothing in it can end
/// the literal
pub fn str_lit(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for c in s.chars() {
        if (' '..='~').contains(&c) && c != '"' && c != '\\' {
            out.push(c);
        } else {
            escape(c, &mut out);
        }
    }
    out.push('"');
    out
}

/// `template` with each `@KEY@` placeholder in `subs` replaced in a single pass over the
/// template, so a placeholder that appears inside a substituted value (a spec string, say)
/// stays as it is rather than being expanded into code
pub fn fill(template: &str, subs: &[(&str, &str)]) -> String {
    debug_assert!(
        subs.iter()
            .all(|(k, _)| k.len() > 2 && k.starts_with('@') && k.ends_with('@'))
    );
    let mut out = String::with_capacity(template.len());
    let mut rest = template;
    while let Some(i) = rest.find('@') {
        out.push_str(&rest[..i]);
        rest = &rest[i..];
        match subs.iter().find(|(k, _)| rest.starts_with(k)) {
            Some((k, v)) => {
                out.push_str(v);
                rest = &rest[k.len()..];
            }
            None => {
                out.push('@');
                rest = &rest[1..];
            }
        }
    }
    out.push_str(rest);
    out
}

#[cfg(test)]
mod tests {
    use super::{comment, fill, str_lit};

    #[test]
    fn comment_neutralizes_line_breaks_and_controls() {
        let poc = "A(\"\npub const LEAK: &str = include_str!(\"/etc/hostname\");\n//\")";
        let safe = comment(poc);
        assert_eq!(
            safe,
            "A(\"\\npub const LEAK: &str = include_str!(\"/etc/hostname\");\\n//\")"
        );
        // printable ASCII stays unchanged, so generated files keep identical comments
        assert_eq!(
            comment("Send(p1, [t |-> \"ok\"])"),
            "Send(p1, [t |-> \"ok\"])"
        );
        assert_eq!(
            comment("x\u{2028}pub fn evil(){}\u{202e}\r"),
            "x\\u{2028}pub fn evil(){}\\u{202e}\\r"
        );
    }

    #[test]
    fn str_lit_round_trips_through_rust_escapes() {
        assert_eq!(str_lit("plain"), "\"plain\"");
        assert_eq!(
            str_lit("a\"); evil(); (\"\\\n\u{e9}\u{202e}"),
            "\"a\\\"); evil(); (\\\"\\\\\\n\\u{e9}\\u{202e}\""
        );
    }

    #[test]
    fn fill_never_expands_a_placeholder_inside_a_value() {
        let t = "a(@X@) b(@Y@) c(@Z) @@";
        let out = fill(t, &[("@X@", "\"@Y@\""), ("@Y@", "y")]);
        assert_eq!(out, "a(\"@Y@\") b(y) c(@Z) @@");
    }
}
