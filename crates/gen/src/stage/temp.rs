//! Temps in staged code
//!
//! Staged code names a temp by a token only the stager makes: `MARK`, a control character no
//! spec text can bring into generated code (`text.rs` escapes every one in a string literal or
//! a comment), then the temp's number. So the reads of a statement or a root are the tokens
//! staged into it, never the bytes of a string literal or of another name that spell a temp's
//! name, and renaming a temp replaces only its tokens. The model file spells each token as
//! the Rust identifier `v<n>` once it is written (`spell`)

use std::fmt;
use std::ops::Range;

/// The first character of a temp's token
const MARK: char = '\u{1}';

/// A temp, by its number
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Temp(pub usize);

impl Temp {
    /// The temp that is exactly the token `code`, if it is one
    pub fn of(code: &str) -> Option<Temp> {
        let mut found = refs(code);
        match (found.next(), found.next()) {
            (Some((r, t)), None) if r == (0..code.len()) => Some(t),
            _ => None,
        }
    }
}

/// The token that names the temp in staged code
impl fmt::Display for Temp {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{MARK}{}", self.0)
    }
}

/// Each temp token in staged `code`, with its bytes, in order
pub fn refs(code: &str) -> impl Iterator<Item = (Range<usize>, Temp)> + '_ {
    code.match_indices(MARK).filter_map(move |(i, _)| {
        let start = i + MARK.len_utf8();
        let len = code[start..].bytes().take_while(u8::is_ascii_digit).count();
        let n = code[start..start + len].parse().ok()?;
        Some((i..start + len, Temp(n)))
    })
}

/// Whether staged `code` is a temp's token
pub fn is_temp(code: &str) -> bool {
    Temp::of(code).is_some()
}

/// Staged `code` with each temp `rename` maps replaced by the temp it maps to
pub fn rename(code: &str, rename: impl Fn(Temp) -> Option<Temp>) -> String {
    let mut out = String::with_capacity(code.len());
    let mut at = 0;
    for (r, t) in refs(code) {
        if let Some(to) = rename(t) {
            out.push_str(&code[at..r.start]);
            out.push_str(&to.to_string());
            at = r.end;
        }
    }
    out.push_str(&code[at..]);
    out
}

/// The model file `code` with each temp's token spelled as the Rust identifier `v<n>`
pub fn spell(code: &str) -> String {
    code.replace(MARK, "v")
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::text;

    #[test]
    fn only_staged_tokens_are_temps() {
        let (a, b) = (Temp(3), Temp(12));
        // a spec string spelling a temp's name, and an identifier that ends like one
        let code = format!("f({a}, {}, ev12, {b}[0])", text::str_lit("v3 \u{1}12"));
        let found: Vec<Temp> = refs(&code).map(|(_, t)| t).collect();
        assert_eq!(found, [a, b]);
        assert_eq!(Temp::of(&a.to_string()), Some(a));
        assert_eq!(Temp::of(&format!("{a}[0]")), None);
        assert_eq!(Temp::of("v3"), None);
        let renamed = rename(&code, |t| (t == a).then_some(Temp(1)));
        assert_eq!(spell(&renamed), r#"f(v1, "v3 \u{1}12", ev12, v12[0])"#);
    }
}
