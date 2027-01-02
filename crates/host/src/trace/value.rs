//! The TLA+ values a generated model's decoders build

use color_eyre::eyre::{Result, bail};
use serde_json::{Value, json};

/// The kind of a compound TLA+ value, as a model's `trace::Kind`
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Set,
    Seq,
    Rec,
    Fun,
}

/// A decoded TLA+ value
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Val {
    Int(i64),
    Bool(bool),
    Str(&'static str),
    Model(&'static str),
    Set(Vec<Val>),
    Seq(Vec<Val>),
    Rec(Vec<(&'static str, Val)>),
    Fun(Vec<(Val, Val)>),
}

impl Kind {
    /// The kind a `KIND_*` code names, None for a code no decoder opens a value with
    pub fn from_code(code: u32) -> Option<Self> {
        match code {
            warpspec_abi::KIND_SET => Some(Self::Set),
            warpspec_abi::KIND_SEQ => Some(Self::Seq),
            warpspec_abi::KIND_REC => Some(Self::Rec),
            warpspec_abi::KIND_FUN => Some(Self::Fun),
            _ => None,
        }
    }
}

impl Val {
    /// The value as JSON: sets and sequences as arrays, records as objects, a function as
    /// an object when its keys are all numbers, all strings, all model values or all Booleans
    /// and as an array of `[key, value]` pairs otherwise, so no two keys share an object key
    pub fn to_json(&self) -> Value {
        match self {
            Val::Int(i) => json!(i),
            Val::Bool(b) => json!(b),
            Val::Str(s) | Val::Model(s) => json!(s),
            Val::Set(xs) | Val::Seq(xs) => Value::Array(xs.iter().map(Val::to_json).collect()),
            Val::Rec(fs) => Value::Object(fs.iter().map(|(n, v)| (n.to_string(), v.to_json())).collect()),
            Val::Fun(kv) => {
                let key = |k: &Val| match k {
                    Val::Int(i) => Some((0, i.to_string())),
                    Val::Bool(b) => Some((1, if *b { "TRUE" } else { "FALSE" }.to_string())),
                    Val::Str(s) => Some((2, s.to_string())),
                    Val::Model(s) => Some((3, s.to_string())),
                    _ => None,
                };
                let keyed: Option<Vec<(u8, String)>> = kv.iter().map(|(k, _)| key(k)).collect();
                let keys = keyed.filter(|ks| ks.iter().all(|(c, _)| *c == ks[0].0)).map(|ks| ks.into_iter().map(|(_, k)| k).collect::<Vec<_>>());
                match keys {
                    Some(keys) => Value::Object(keys.into_iter().zip(kv).map(|(k, (_, v))| (k, v.to_json())).collect()),
                    None => Value::Array(kv.iter().map(|(k, v)| json!([k.to_json(), v.to_json()])).collect()),
                }
            }
        }
    }

    /// Appends the value as TLA+ text, the way TLC prints it and a generated model's
    /// `trace::Text` writes it
    pub fn write_tla(&self, out: &mut String) {
        use std::fmt::Write as _;
        let list = |out: &mut String, open: &str, xs: &[Val], close: &str| {
            out.push_str(open);
            for (i, x) in xs.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                x.write_tla(out);
            }
            out.push_str(close);
        };
        match self {
            Val::Int(i) => {
                let _ = write!(out, "{i}");
            }
            Val::Bool(b) => out.push_str(if *b { "TRUE" } else { "FALSE" }),
            Val::Str(s) => {
                out.push('"');
                // TLC escapes a string's quotes, backslashes and control characters
                for c in s.chars() {
                    match c {
                        '"' => out.push_str("\\\""),
                        '\\' => out.push_str("\\\\"),
                        '\n' => out.push_str("\\n"),
                        '\r' => out.push_str("\\r"),
                        '\t' => out.push_str("\\t"),
                        '\x0c' => out.push_str("\\f"),
                        c => out.push(c),
                    }
                }
                out.push('"');
            }
            Val::Model(s) => out.push_str(s),
            Val::Set(xs) => list(out, "{", xs, "}"),
            Val::Seq(xs) => list(out, "<<", xs, ">>"),
            Val::Rec(fs) => {
                out.push('[');
                for (i, (n, v)) in fs.iter().enumerate() {
                    if i > 0 {
                        out.push_str(", ");
                    }
                    out.push_str(n);
                    out.push_str(" |-> ");
                    v.write_tla(out);
                }
                out.push(']');
            }
            Val::Fun(kv) => {
                out.push('(');
                for (i, (k, v)) in kv.iter().enumerate() {
                    if i > 0 {
                        out.push_str(" @@ ");
                    }
                    k.write_tla(out);
                    out.push_str(" :> ");
                    v.write_tla(out);
                }
                out.push(')');
            }
        }
    }
}

/// One compound value being built
struct Frame {
    kind: Kind,
    items: Vec<Val>,
    fields: Vec<&'static str>,
}

/// Builds a `Val` from a model's `trace::Visit` calls, which `models!` forwards here
#[derive(Default)]
pub struct Builder {
    stack: Vec<Frame>,
    done: Option<Val>,
}

impl Builder {
    fn push(&mut self, v: Val) {
        match self.stack.last_mut() {
            Some(f) => f.items.push(v),
            None => self.done = Some(v),
        }
    }

    pub fn int(&mut self, v: i64) {
        self.push(Val::Int(v));
    }

    pub fn boolean(&mut self, v: bool) {
        self.push(Val::Bool(v));
    }

    pub fn string(&mut self, s: &'static str) {
        self.push(Val::Str(s));
    }

    pub fn model_value(&mut self, s: &'static str) {
        self.push(Val::Model(s));
    }

    pub fn open(&mut self, kind: Kind) {
        self.stack.push(Frame { kind, items: Vec::new(), fields: Vec::new() });
    }

    pub fn field(&mut self, name: &'static str) {
        if let Some(f) = self.stack.last_mut() {
            f.fields.push(name);
        }
    }

    pub fn close(&mut self) {
        let Some(f) = self.stack.pop() else { return };
        let v = match f.kind {
            Kind::Set => Val::Set(f.items),
            Kind::Seq => Val::Seq(f.items),
            Kind::Rec => Val::Rec(f.fields.into_iter().zip(f.items).collect()),
            Kind::Fun => {
                let mut it = f.items.into_iter();
                let mut kv = Vec::new();
                while let (Some(k), Some(v)) = (it.next(), it.next()) {
                    kv.push((k, v));
                }

                // a runtime domain is known only after all present keys have arrived
                if kv.iter().all(|(k, _)| matches!(k, Val::Int(i) if *i > 0 && *i as u64 <= kv.len() as u64)) {
                    kv.sort_by_key(|(k, _)| match k { Val::Int(i) => *i, _ => unreachable!() });
                    Val::Seq(kv.into_iter().map(|(_, v)| v).collect())
                } else if kv.iter().all(|(k, _)| matches!(k, Val::Str(n) if warpspec_intern::is_name(n))) {
                    Val::Rec(kv.into_iter().map(|(k, v)| match k { Val::Str(n) => (n, v), _ => unreachable!() }).collect())
                } else {
                    Val::Fun(kv)
                }
            }
        };
        self.push(v);
    }

    /// The value the calls built, once every compound value is closed
    pub fn finish(self) -> Result<Val> {
        if !self.stack.is_empty() {
            bail!("decoder left {} values open", self.stack.len());
        }

        self.done.ok_or_else(|| MissingValue.into())
    }
}

/// A lazy value can fail before the decoder emits its first event
#[derive(Debug)]
pub(super) struct MissingValue;

impl std::fmt::Display for MissingValue {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("decoder produced no value")
    }
}

impl std::error::Error for MissingValue {}
