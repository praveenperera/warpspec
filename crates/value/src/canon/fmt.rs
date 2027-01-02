//! Canonical values as TLC prints them in a trace
//!
//! `TRUE`, `-3`, `"a\"b"` (see [`write_str_lit`]), model values by name, `{1, 2}`, `<<1, 2>>`,
//! `[a |-> 1, b |-> 2]` for a record whose fields are all names ([`is_name`]), and
//! `(k1 :> v1 @@ k2 :> v2)` for any other function, a record with a field such as `"node-1"`
//! included. Members print in the store's order, which is TLC's
//!
//! A record prints as TLC prints the function on its field names (`FcnRcdValue`). TLC prints
//! a `RecordValue` with a field that is no name, such as `node-1`, as `[node-1 |-> 1]`
//! instead, so the boundary from TLC's object model admits a `RecordValue` only when every
//! field is a name, where the two print alike

use std::fmt::{self, Write};

use super::{Node, Read};
use crate::text::{is_name, write_str_lit};

/// Whether a record of these fields prints with field names, as TLC prints a function on
/// names
pub fn prints_as_record<S: Read + ?Sized>(s: &S, fields: &[(S::Str, S::Child)]) -> bool {
    fields.iter().all(|(n, _)| is_name(s.str_text(n)))
}

/// `v` as TLC prints it in a trace
pub fn to_tlc_string<'s, S: Read + ?Sized>(s: &'s S, v: S::Ref<'s>) -> String {
    node_string(s, s.node(v))
}

pub(super) fn node_string<'s, S: Read + ?Sized>(s: &'s S, v: Node<'s, S>) -> String {
    let mut out = String::new();
    write_node(s, v, &mut out).expect("writing to a String never fails");
    out
}

/// Writes `v` as TLC prints it in a trace
pub fn write_tlc<'s, S: Read + ?Sized>(
    s: &'s S,
    v: S::Ref<'s>,
    out: &mut impl Write,
) -> fmt::Result {
    write_node(s, s.node(v), out)
}

fn write_list<S: Read + ?Sized>(s: &S, xs: &[S::Child], out: &mut impl Write) -> fmt::Result {
    for (i, x) in xs.iter().enumerate() {
        if i > 0 {
            out.write_str(", ")?;
        }
        write_tlc(s, s.child(x), out)?;
    }
    Ok(())
}

fn write_node<'s, S: Read + ?Sized>(s: &'s S, v: Node<'s, S>, out: &mut impl Write) -> fmt::Result {
    match v {
        Node::Bool(b) => out.write_str(if b { "TRUE" } else { "FALSE" }),
        Node::Int(i) => write!(out, "{i}"),
        Node::Str(x) => write_str_lit(out, s.str_text(x)),
        Node::Model(m) => out.write_str(s.model_name(m)),
        Node::Set(xs) | Node::Unsorted(xs) => {
            out.write_char('{')?;
            write_list(s, xs, out)?;
            out.write_char('}')
        }
        // an error that prints one sorts the part first, and so never gets here
        Node::Unlisted(part) => {
            out.write_str("a set of values of ")?;
            write_tlc(s, s.child(part), out)
        }
        Node::Seq(xs) => {
            out.write_str("<<")?;
            write_list(s, xs, out)?;
            out.write_str(">>")
        }
        Node::Rec(fs) if prints_as_record(s, fs) => {
            out.write_char('[')?;
            for (i, (n, x)) in fs.iter().enumerate() {
                if i > 0 {
                    out.write_str(", ")?;
                }
                write!(out, "{} |-> ", s.str_text(n))?;
                write_tlc(s, s.child(x), out)?;
            }
            out.write_char(']')
        }
        Node::Rec(fs) => {
            out.write_char('(')?;
            for (i, (n, x)) in fs.iter().enumerate() {
                if i > 0 {
                    out.write_str(" @@ ")?;
                }
                write_str_lit(out, s.str_text(n))?;
                out.write_str(" :> ")?;
                write_tlc(s, s.child(x), out)?;
            }
            out.write_char(')')
        }
        Node::Fun(kv) => {
            out.write_char('(')?;
            for (i, (k, x)) in kv.iter().enumerate() {
                if i > 0 {
                    out.write_str(" @@ ")?;
                }
                write_tlc(s, s.child(k), out)?;
                out.write_str(" :> ")?;
                write_tlc(s, s.child(x), out)?;
            }
            out.write_char(')')
        }
    }
}
