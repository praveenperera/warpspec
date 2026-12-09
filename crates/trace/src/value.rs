//! Decoded TLA+ values, printed as TLC prints them and as the runner's JSON

use std::fmt;

use serde::{Deserialize, Serialize};
use serde_json::{Map, Value};

/// A TLA+ value decoded from a state
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Val {
    Int(i64),
    Bool(bool),
    Str(String),
    /// A model value, or a set TLC prints as its description (such as `Nat`)
    Model(String),
    Set(Vec<Val>),
    Seq(Vec<Val>),
    Rec(Vec<(String, Val)>),
    Fun(Vec<(Val, Val)>),
}

impl Val {
    /// The value as JSON: sets and sequences as arrays, records as objects, a function as an
    /// object when its keys are all numbers, all strings, all model values or all Booleans
    /// and as an array of `[key, value]` pairs otherwise, so no two keys share an object key.
    /// Object keys are sorted, as the CPU runner's JSON sorts them
    pub fn to_json(&self) -> Value {
        match self {
            Val::Int(i) => Value::from(*i),
            Val::Bool(b) => Value::Bool(*b),
            Val::Str(s) | Val::Model(s) => Value::String(s.clone()),
            Val::Set(xs) | Val::Seq(xs) => Value::Array(xs.iter().map(Val::to_json).collect()),
            Val::Rec(fs) => sorted(fs.iter().map(|(n, v)| (n.clone(), v.to_json()))),
            Val::Fun(kv) => {
                let key = |k: &Val| match k {
                    Val::Int(i) => Some((0, i.to_string())),
                    Val::Bool(b) => Some((1, if *b { "TRUE" } else { "FALSE" }.to_string())),
                    Val::Str(s) => Some((2, s.clone())),
                    Val::Model(s) => Some((3, s.clone())),
                    _ => None,
                };
                let keyed: Option<Vec<(u8, String)>> = kv.iter().map(|(k, _)| key(k)).collect();
                match keyed.filter(|ks| ks.iter().all(|(c, _)| *c == ks[0].0)) {
                    Some(keys) => sorted(
                        keys.into_iter()
                            .zip(kv)
                            .map(|((_, k), (_, v))| (k, v.to_json())),
                    ),
                    None => Value::Array(
                        kv.iter()
                            .map(|(k, v)| Value::Array(vec![k.to_json(), v.to_json()]))
                            .collect(),
                    ),
                }
            }
        }
    }

    /// Writes the value as TLC prints it
    pub fn write_tla(&self, w: &mut dyn fmt::Write) -> fmt::Result {
        match self {
            Val::Int(i) => write!(w, "{i}"),
            Val::Bool(b) => w.write_str(if *b { "TRUE" } else { "FALSE" }),
            Val::Str(s) => write_string(w, s),
            Val::Model(s) => w.write_str(s),
            Val::Set(xs) => list(w, xs, "{", "}"),
            Val::Seq(xs) => list(w, xs, "<<", ">>"),
            Val::Rec(fs) => {
                w.write_str("[")?;
                for (i, (n, v)) in fs.iter().enumerate() {
                    if i > 0 {
                        w.write_str(", ")?;
                    }
                    write!(w, "{n} |-> ")?;
                    v.write_tla(w)?;
                }
                w.write_str("]")
            }
            Val::Fun(kv) => {
                w.write_str("(")?;
                for (i, (k, v)) in kv.iter().enumerate() {
                    if i > 0 {
                        w.write_str(" @@ ")?;
                    }
                    k.write_tla(w)?;
                    w.write_str(" :> ")?;
                    v.write_tla(w)?;
                }
                w.write_str(")")
            }
        }
    }

    /// The value as TLC prints it
    pub fn to_tla(&self) -> String {
        let mut s = String::new();
        // writing to a String cannot fail
        let _ = self.write_tla(&mut s);
        s
    }
}

impl fmt::Display for Val {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.write_tla(f)
    }
}

/// `xs` between `open` and `close`, separated by commas
fn list(w: &mut dyn fmt::Write, xs: &[Val], open: &str, close: &str) -> fmt::Result {
    w.write_str(open)?;
    for (i, x) in xs.iter().enumerate() {
        if i > 0 {
            w.write_str(", ")?;
        }
        x.write_tla(w)?;
    }
    w.write_str(close)
}

/// A JSON object with its keys in sorted order, whether or not serde_json keeps insertion order
fn sorted(pairs: impl Iterator<Item = (String, Value)>) -> Value {
    let mut pairs: Vec<(String, Value)> = pairs.collect();
    pairs.sort_by(|a, b| a.0.cmp(&b.0));
    Value::Object(pairs.into_iter().collect::<Map<String, Value>>())
}

/// A string literal as TLC prints it: quotes, backslashes and control characters escaped
fn write_string(w: &mut dyn fmt::Write, s: &str) -> fmt::Result {
    w.write_char('"')?;
    for c in s.chars() {
        match c {
            '"' => w.write_str("\\\"")?,
            '\\' => w.write_str("\\\\")?,
            '\n' => w.write_str("\\n")?,
            '\r' => w.write_str("\\r")?,
            '\t' => w.write_str("\\t")?,
            '\x0c' => w.write_str("\\f")?,
            c => w.write_char(c)?,
        }
    }
    w.write_char('"')
}

/// Builds a JSON object from `(key, value)` pairs with its keys sorted
pub(crate) fn object(pairs: impl IntoIterator<Item = (String, Value)>) -> Value {
    sorted(pairs.into_iter())
}

#[cfg(test)]
mod tests {
    use serde_json::json;

    use super::*;

    #[test]
    fn prints_as_tlc() {
        let v = Val::Fun(vec![
            (Val::Str("node-1".into()), Val::Int(0)),
            (Val::Str("ok".into()), Val::Int(-3)),
        ]);
        assert_eq!(v.to_tla(), r#"("node-1" :> 0 @@ "ok" :> -3)"#);
        let r = Val::Rec(vec![
            ("n".into(), Val::Int(0)),
            ("who".into(), Val::Model("p1".into())),
        ]);
        assert_eq!(
            Val::Seq(vec![r.clone(), r]).to_tla(),
            "<<[n |-> 0, who |-> p1], [n |-> 0, who |-> p1]>>"
        );
        assert_eq!(
            Val::Set(vec![
                Val::Set(vec![]),
                Val::Set(vec![Val::Model("a".into())])
            ])
            .to_tla(),
            "{{}, {a}}"
        );
        assert_eq!(
            Val::Str("say \"hi\"\n\\".into()).to_tla(),
            r#""say \"hi\"\n\\""#
        );
        assert_eq!(Val::Bool(true).to_tla(), "TRUE");
    }

    #[test]
    fn json_keys_stay_apart_and_sorted() {
        let f = Val::Fun(vec![
            (Val::Model("p".into()), Val::Int(1)),
            (Val::Str("p".into()), Val::Int(2)),
        ]);
        assert_eq!(f.to_json(), json!([["p", 1], ["p", 2]]));
        let g = Val::Fun(vec![
            (Val::Model("q".into()), Val::Int(2)),
            (Val::Model("p".into()), Val::Int(1)),
        ]);
        assert_eq!(g.to_json().to_string(), r#"{"p":1,"q":2}"#);
        let r = Val::Rec(vec![("who".into(), Val::Int(1)), ("n".into(), Val::Int(0))]);
        assert_eq!(r.to_json().to_string(), r#"{"n":0,"who":1}"#);
    }
}
