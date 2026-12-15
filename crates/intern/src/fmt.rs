//! Values as TLC prints them in a trace
//!
//! `TRUE`, `-3`, `"a\"b"` (quotes, backslashes, `\n`, `\r`, `\t` and `\f` escaped), model
//! values by name, `{1, 2}`, `<<1, 2>>`, `[a |-> 1, b |-> 2]` for a record whose fields are
//! all names, and `(k1 :> v1 @@ k2 :> v2)` for any other function, a record with a field
//! such as `"node-1"` included. Members print in this arena's order (see [`crate::order`])

use std::fmt::{self, Write};

use crate::arena::InternArena;
use crate::value::{ArenaVal, Handle, StrId};

/// Whether TLC's FcnRcdValue.isName permits a bare field name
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

/// Writes `s` as a TLA+ string literal with TLC's escapes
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
    let mut out = String::new();
    write_str_lit(&mut out, s).expect("writing to a String never fails");
    out
}

impl InternArena {
    /// Whether the canonical graph on these strings prints with record fields
    pub fn prints_as_record(&self, fields: &[(StrId, Handle)]) -> bool {
        fields.iter().all(|&(n, _)| is_name(self.str(n)))
    }

    /// The value as TLC prints it in a trace
    pub fn rt_fmt_tlc(&self, h: Handle) -> String {
        let mut s = String::new();
        self.fmt_tlc(h, &mut s)
            .expect("writing to a String never fails");
        s
    }

    /// Writes the value as TLC prints it in a trace
    pub fn fmt_tlc(&self, h: Handle, out: &mut impl Write) -> fmt::Result {
        self.fmt_val(self.get(h), out)
    }

    pub(crate) fn fmt_val_string(&self, v: &ArenaVal) -> String {
        let mut s = String::new();
        self.fmt_val(v, &mut s)
            .expect("writing to a String never fails");
        s
    }

    fn fmt_list(&self, xs: &[Handle], out: &mut impl Write) -> fmt::Result {
        for (i, &x) in xs.iter().enumerate() {
            if i > 0 {
                out.write_str(", ")?;
            }
            self.fmt_tlc(x, out)?;
        }
        Ok(())
    }

    fn fmt_val(&self, v: &ArenaVal, out: &mut impl Write) -> fmt::Result {
        match v {
            ArenaVal::Bool(b) => out.write_str(if *b { "TRUE" } else { "FALSE" }),
            ArenaVal::Int(i) => write!(out, "{i}"),
            ArenaVal::Str(s) => write_str_lit(out, self.str(*s)),
            ArenaVal::Model(m) => out.write_str(self.model_name(*m)),
            ArenaVal::Set(xs) => {
                out.write_char('{')?;
                self.fmt_list(xs, out)?;
                out.write_char('}')
            }
            ArenaVal::Seq(xs) => {
                out.write_str("<<")?;
                self.fmt_list(xs, out)?;
                out.write_str(">>")
            }
            ArenaVal::Record(fs) if self.prints_as_record(fs) => {
                out.write_char('[')?;
                for (i, &(n, x)) in fs.iter().enumerate() {
                    if i > 0 {
                        out.write_str(", ")?;
                    }
                    write!(out, "{} |-> ", self.str(n))?;
                    self.fmt_tlc(x, out)?;
                }
                out.write_char(']')
            }
            ArenaVal::Record(fs) => {
                out.write_char('(')?;
                for (i, &(n, x)) in fs.iter().enumerate() {
                    if i > 0 {
                        out.write_str(" @@ ")?;
                    }
                    write_str_lit(out, self.str(n))?;
                    out.write_str(" :> ")?;
                    self.fmt_tlc(x, out)?;
                }
                out.write_char(')')
            }
            ArenaVal::Func(kv) => {
                out.write_char('(')?;
                for (i, &(k, x)) in kv.iter().enumerate() {
                    if i > 0 {
                        out.write_str(" @@ ")?;
                    }
                    self.fmt_tlc(k, out)?;
                    out.write_str(" :> ")?;
                    self.fmt_tlc(x, out)?;
                }
                out.write_char(')')
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::is_name;

    #[test]
    fn a_surrogate_pair_cannot_supply_a_bmp_letter_or_digit() {
        assert!(is_name("A1"));
        assert!(!is_name("\u{10041}"));
        assert!(!is_name("A\u{10031}"));
    }
}
