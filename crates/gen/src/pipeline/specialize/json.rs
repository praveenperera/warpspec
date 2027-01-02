//! The text Json's conversions give for a value known at compile time
//!
//! TLC converts a value as it holds it: a record built right there lists its fields as the spec
//! writes them, one it normalized lists them in the order of their names, and a function on
//! `1..n` is no tuple. Where the syntax does not tell, or the value is only known to the run,
//! the conversion has no text here

use std::fmt::Write as _;

use warpspec_sema::hir::{BuiltinId, Expr, ExprKind, JavaNative};
use warpspec_value::canon::{CanonValue, Node, Reader, to_tlc_string};
use warpspec_value::text::write_json_str;

use super::env::Env;
use super::{R, Spec, St, sorts};
use crate::pipeline::core_ir::{CoreVal, Sort};

/// How many constructors deep a value is converted from its syntax
const DEPTH: u32 = 8;

/// One conversion of the Json module
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Json {
    /// `ToJson`: a tuple or set as an array, a record or function as an object
    Node,
    /// `ToJsonArray`, which takes a tuple or a set
    Array,
    /// `ToJsonObject`, which takes a record, or a tuple as an object keyed from 0
    Object,
}

impl Json {
    pub(super) fn of(b: BuiltinId, args: &[Expr]) -> Option<(Self, &Expr)> {
        let BuiltinId::Java(method) = b else {
            return None;
        };
        let form = match method {
            JavaNative::ToJson => Self::Node,
            JavaNative::ToJsonArray => Self::Array,
            JavaNative::ToJsonObject => Self::Object,
            _ => return None,
        };
        let [operand] = args else {
            return None;
        };
        Some((form, operand))
    }
}

impl<'a> Spec<'a> {
    /// The text `form` gives for `e`, none where only a run can tell
    pub(super) fn json(
        &mut self,
        form: Json,
        e: &'a Expr,
        env: &Env<'a>,
        st: &St<'a>,
    ) -> R<Option<String>> {
        let mut out = String::new();
        let converted = match form {
            Json::Node => self.json_node(e, env, st, DEPTH, &mut out)?,
            Json::Array => match self.built(e, env, DEPTH) {
                Some((tuple, _)) if matches!(tuple.kind, ExprKind::Tuple(_)) => {
                    self.json_node(e, env, st, DEPTH, &mut out)?
                }
                Some(_) => None,
                None => match self.held_value(e, env, st)? {
                    Some(v) if matches!(v.node(), Node::Set(_)) => write_node(&v, &mut out),
                    Some(_) | None => None,
                },
            },
            Json::Object => match self.built(e, env, DEPTH) {
                Some((built, inner)) if let ExprKind::Tuple(xs) = &built.kind => {
                    let keys = (0..xs.len()).map(|i| i.to_string());
                    self.json_object(keys.zip(xs), &inner, st, DEPTH, &mut out)?
                }
                Some(_) => self.json_node(e, env, st, DEPTH, &mut out)?,
                None => match self.held_value(e, env, st)? {
                    Some(v) if matches!(v.node(), Node::Rec(_) | Node::Fun(_)) => {
                        write_node(&v, &mut out)
                    }
                    Some(_) | None => None,
                },
            },
        };
        Ok(converted.map(|()| out))
    }

    /// Writes `e` as `ToJson` converts it
    fn json_node(
        &mut self,
        e: &'a Expr,
        env: &Env<'a>,
        st: &St<'a>,
        depth: u32,
        out: &mut String,
    ) -> R<Option<()>> {
        if let Some(depth) = depth.checked_sub(1)
            && let Some((built, env)) = self.built(e, env, depth)
        {
            match &built.kind {
                ExprKind::Tuple(xs) => {
                    out.push('[');
                    for (i, x) in xs.iter().enumerate() {
                        if i > 0 {
                            out.push(',');
                        }
                        if self.json_node(x, &env, st, depth, out)?.is_none() {
                            return Ok(None);
                        }
                    }
                    out.push(']');
                    return Ok(Some(()));
                }
                ExprKind::Record(fs) if self.writes_names(fs) => {
                    let names = &self.input.program.names;
                    let fields = (fs.iter()).map(|(n, x)| (names.text(*n).to_owned(), x));
                    return self.json_object(fields, &env, st, depth, out);
                }
                _ => {}
            }
        }
        let held = self.held_value(e, env, st)?;
        Ok(held.and_then(|v| write_node(&v, out)))
    }

    fn json_object(
        &mut self,
        fields: impl Iterator<Item = (String, &'a Expr)>,
        env: &Env<'a>,
        st: &St<'a>,
        depth: u32,
        out: &mut String,
    ) -> R<Option<()>> {
        out.push('{');
        for (i, (name, x)) in fields.enumerate() {
            if i > 0 {
                out.push(',');
            }
            write_json_str(out, &name).expect("writing to a String never fails");
            out.push(':');
            if self.json_node(x, env, st, depth, out)?.is_none() {
                return Ok(None);
            }
        }
        out.push('}');
        Ok(Some(()))
    }

    /// The value of `e` where the run adds nothing to it and TLC holds its sets, records and
    /// functions in the order the value tells
    fn held_value(&mut self, e: &'a Expr, env: &Env<'a>, st: &St<'a>) -> R<Option<CanonValue>> {
        let v = self.value(e, env, st)?;
        let sort = sorts::of(&v);
        let listed = !self.may_be_unlisted(st, e, env, &v);
        let ordered =
            self.normalized(e, st) || !holds_function(&sort) && !self.order_unknown(&sort);
        Ok(match v {
            CoreVal::Static(v) if listed && ordered => Some(v),
            CoreVal::Static(_) | CoreVal::Dynamic(..) => None,
        })
    }
}

/// Whether a value of sort `s` may hold a function other than a tuple or record
fn holds_function(s: &Sort) -> bool {
    match s {
        Sort::Bottom | Sort::Bool | Sort::Int | Sort::Str | Sort::Symbol | Sort::Model => false,
        Sort::Dynamic | Sort::Function { .. } => true,
        Sort::Set(x) | Sort::Seq(x) => holds_function(x),
        Sort::Tuple(xs) => xs.iter().any(holds_function),
        Sort::Record(fs) => fs.values().any(holds_function),
        Sort::Variants(rows) => rows.iter().flat_map(|fs| fs.values()).any(holds_function),
    }
}

/// Writes `v` as `ToJson` converts a normalized value, none for two keys of one text
fn write_node(v: &CanonValue, out: &mut String) -> Option<()> {
    let text = |out: &mut String, s: &str| {
        write_json_str(out, s).expect("writing to a String never fails");
    };
    let object = |out: &mut String, fields: &[(String, &CanonValue)]| {
        out.push('{');
        for (i, (key, x)) in fields.iter().enumerate() {
            if fields[..i].iter().any(|(earlier, _)| earlier == key) {
                return None;
            }
            if i > 0 {
                out.push(',');
            }
            text(out, key);
            out.push(':');
            write_node(x, out)?;
        }
        out.push('}');
        Some(())
    };
    match v.node() {
        Node::Bool(b) => out.push_str(if b { "true" } else { "false" }),
        Node::Int(i) => write!(out, "{i}").expect("writing to a String never fails"),
        Node::Str(s) => text(out, s.as_str()),
        Node::Model(m) => text(out, m.as_str()),
        Node::Set(xs) | Node::Seq(xs) => {
            out.push('[');
            for (i, x) in xs.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                write_node(x, out)?;
            }
            out.push(']');
        }
        Node::Rec(fs) => {
            let fields: Vec<_> = fs.iter().map(|(n, x)| (n.as_str().to_owned(), x)).collect();
            object(out, &fields)?;
        }
        Node::Fun(entries) => {
            let key = |k: &CanonValue| match k.node() {
                Node::Str(s) => s.as_str().to_owned(),
                _ => to_tlc_string(&Reader, k),
            };
            let fields: Vec<_> = entries.iter().map(|(k, x)| (key(k), x)).collect();
            object(out, &fields)?;
        }
    }
    Some(())
}
