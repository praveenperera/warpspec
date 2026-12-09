//! The observation log `warpspec conform` reads: either JSON Lines (one JSON object per line)
//! or a single top-level JSON array of JSON objects (`[{...}, {...}]`), each a full or partial
//! assignment of the spec's variables with an optional action name
//!
//! Parsing is in two steps. [`RawLog::parse`] reads the JSON alone, so a malformed log stops
//! before any model is built. [`RawLog::resolve`] then reads each observation against the spec's
//! variable and action names into a [`Log`], whose observations name variables by index and
//! actions by the slots that build them, so matching never looks at a name again
//!
//! An observation is either flat, `{"x": 1, "msgs": [...], "action": "Send"}`, or an envelope,
//! `{"state": {"x": 1}, "action": "Send", "timestamp": 123, "trace_id": "t1"}`. It is an
//! envelope when `"state"` holds a JSON object and the spec has no variable named `state`: its
//! variable assignments come from `"state"` (where unknown variable names are rejected), its
//! optional action from `"action"`, and extra non-spec top-level metadata keys (timestamps,
//! trace IDs, etc.) are ignored; top-level keys that name a spec variable (other than `action`)
//! or mistype `action`'s casing are rejected so misplaced constraints never silently become
//! wildcards. In a flat observation, `"action"` names the action unless the spec has a variable
//! of that name, and every other key must name a variable of the spec so typos are rejected
//! instead of silently turning into wildcard observations

use std::fmt;

use serde_json::Value;

use crate::trace::Val;

/// A line of the log that did not parse, or names what the spec lacks
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LogError {
    /// The 1-based line of the log file, or `None` for the log as a whole
    pub line: Option<usize>,
    pub message: String,
}

impl fmt::Display for LogError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.line {
            Some(n) => write!(f, "log line {n}: {}", self.message),
            None => write!(f, "log: {}", self.message),
        }
    }
}

impl std::error::Error for LogError {}

fn at(line: usize, message: impl Into<String>) -> LogError {
    LogError { line: Some(line), message: message.into() }
}

/// One observation of the log as JSON gave it, before the spec's names resolve it
#[derive(Debug, Clone)]
pub struct RawLine {
    /// The 1-based line of a JSON Lines log, or 1-based element number in a JSON array log
    pub line: usize,
    pub fields: serde_json::Map<String, Value>,
}

/// The log's observations as JSON objects; blank lines in JSON Lines are skipped while keeping
/// the file's line numbering
#[derive(Debug, Clone)]
pub struct RawLog {
    pub lines: Vec<RawLine>,
}

impl RawLog {
    /// Reads `text` as either a single top-level JSON array of JSON objects (`[{...}, ...]`)
    /// or JSON Lines (each non-blank line one JSON object)
    pub fn parse(text: &str) -> Result<Self, LogError> {
        let trimmed = text.trim();
        if trimmed.is_empty() {
            return Err(LogError { line: None, message: "the log holds no observations".to_string() });
        }
        if trimmed.starts_with('[') {
            let items = match serde_json::from_str::<Value>(text) {
                Ok(Value::Array(items)) => items,
                Ok(other) => return Err(at(1, format!("expected a JSON array, found {}", kind_of(&other)))),
                Err(e) => return Err(at(e.line().max(1), format!("malformed JSON: {e}"))),
            };
            if items.is_empty() {
                return Err(LogError { line: None, message: "the log holds no observations".to_string() });
            }
            let mut lines = Vec::with_capacity(items.len());
            for (i, item) in items.into_iter().enumerate() {
                let pos = i + 1;
                match item {
                    Value::Object(fields) => lines.push(RawLine { line: pos, fields }),
                    other => return Err(at(pos, format!("expected a JSON object, found {}", kind_of(&other)))),
                }
            }
            return Ok(Self { lines });
        }
        let mut lines = Vec::new();
        for (i, l) in text.lines().enumerate() {
            let line = i + 1;
            if l.trim().is_empty() {
                continue;
            }
            match serde_json::from_str::<Value>(l) {
                Ok(Value::Object(fields)) => lines.push(RawLine { line, fields }),
                Ok(other) => return Err(at(line, format!("expected a JSON object, found {}", kind_of(&other)))),
                Err(e) => return Err(at(line, format!("malformed JSON: {e}"))),
            }
        }
        if lines.is_empty() {
            return Err(LogError { line: None, message: "the log holds no observations".to_string() });
        }
        Ok(Self { lines })
    }

    /// Reads each line against the spec's variables (`vars`, in `decode_var` order) and the
    /// action of each slot (`slots`)
    pub fn resolve(&self, vars: &[&str], slots: &[&str]) -> Result<Log, LogError> {
        let steps = self.lines.iter().map(|l| Observation::resolve(l, vars, slots)).collect::<Result<_, _>>()?;
        Ok(Log { steps })
    }
}

/// The log, resolved against the spec
#[derive(Debug, Clone)]
pub struct Log {
    /// One observation per non-blank line, in order; never empty
    pub steps: Vec<Observation>,
}

/// What one observation of the log saw
#[derive(Debug, Clone)]
pub struct Observation {
    /// The 1-based line of a JSON Lines log, or 1-based element number in a JSON array log
    pub line: usize,
    /// The variables it gives, ascending by variable index; the others match any value
    pub vars: Vec<VarObs>,
    /// The action that took the step to this state, when the line names one
    pub action: Option<ActionFilter>,
}

/// One observed variable
#[derive(Debug, Clone)]
pub struct VarObs {
    /// The variable's index, as `decode_var` numbers it
    pub var: usize,
    pub value: Observed,
    /// The value as the log wrote it, for reports
    pub raw: Value,
}

/// An action a line names, with the slots whose action it is
#[derive(Debug, Clone)]
pub struct ActionFilter {
    pub name: String,
    /// Never empty: a name no slot has is refused when the log is resolved
    pub slots: Vec<u32>,
}

impl ActionFilter {
    pub fn allows(&self, slot: u32) -> bool {
        self.slots.contains(&slot)
    }
}

/// The operator an action names: `Send` for the call `Send(p1,0)`
fn op_name(action: &str) -> &str {
    action.split_once('(').map_or(action, |(op, _)| op)
}

impl Observation {
    fn resolve(raw: &RawLine, vars: &[&str], slots: &[&str]) -> Result<Self, LogError> {
        let line = raw.line;
        let has_var = |n: &str| vars.contains(&n);
        let envelope = !has_var("state") && matches!(raw.fields.get("state"), Some(Value::Object(_)));
        let (assigned, action) = if envelope {
            for k in raw.fields.keys() {
                if k == "state" || k == "action" {
                    continue;
                }
                if k.eq_ignore_ascii_case("action") {
                    return Err(at(line, format!("unknown envelope key {k}; use \"action\" to filter by action name")));
                }
                if has_var(k) {
                    return Err(at(line, format!("spec variable {k} sits outside \"state\" in an envelope observation; move it inside \"state\"")));
                }
            }
            let Some(Value::Object(state)) = raw.fields.get("state") else { unreachable!("checked above") };
            (state.iter().collect::<Vec<_>>(), raw.fields.get("action"))
        } else {
            let action = if has_var("action") { None } else { raw.fields.get("action") };
            (raw.fields.iter().filter(|(k, _)| has_var(k) || *k != "action").collect(), action)
        };

        let mut obs = Vec::with_capacity(assigned.len());
        for (name, v) in assigned {
            let Some(var) = vars.iter().position(|n| n == name) else {
                return Err(at(line, format!("unknown variable {name}; the spec's variables are {}", vars.join(", "))));
            };
            let value = Observed::parse(v).map_err(|e| at(line, format!("variable {name}: {e}")))?;
            obs.push(VarObs { var, value, raw: v.clone() });
        }
        obs.sort_by_key(|o| o.var);

        let action = match action {
            None | Some(Value::Null) => None,
            Some(Value::String(name)) => {
                let matching: Vec<u32> = slots.iter().enumerate().filter(|(_, s)| **s == name || op_name(s) == name).map(|(k, _)| k as u32).collect();
                if matching.is_empty() {
                    let mut known: Vec<&str> = slots.iter().map(|s| op_name(s)).collect();
                    known.dedup();
                    return Err(at(line, format!("unknown action {name}; the spec's actions are {}", known.join(", "))));
                }
                Some(ActionFilter { name: name.clone(), slots: matching })
            }
            Some(other) => return Err(at(line, format!("the action must be a string, found {}", kind_of(other)))),
        };
        Ok(Self { line, vars: obs, action })
    }
}

fn kind_of(v: &Value) -> &'static str {
    match v {
        Value::Null => "null",
        Value::Bool(_) => "a Boolean",
        Value::Number(_) => "a number",
        Value::String(_) => "a string",
        Value::Array(_) => "an array",
        Value::Object(_) => "an object",
    }
}

/// A value the log gives, which matches TLA+ values as their JSON forms do. The `#set`,
/// `#tup`, `#map` and `#bigint` objects are the Informal Trace Format's, for a log that must
/// say which kind of value it means
#[derive(Debug, Clone)]
pub enum Observed {
    Int(i64),
    Bool(bool),
    /// A string: a TLA+ string or a model value of that name
    Text(String),
    /// An array: a sequence or a function on `1..n` in order, a set in any order, or, when
    /// every element is a `[key, value]` pair, a function of those pairs, as a trace writes a
    /// function whose keys an object cannot hold
    List(Vec<Observed>),
    /// `{"#tup": [...]}`: a sequence, or a function on `1..n`, in order
    Tuple(Vec<Observed>),
    /// `{"#set": [...]}`: a set, duplicates dropped
    Set(Vec<Observed>),
    /// An object: a record, or a function whose keys print as the object's keys (integers in
    /// decimal, Booleans as `TRUE` and `FALSE`, strings and model values as themselves)
    Object(Vec<(String, Observed)>),
    /// `{"#map": [[k, v], ...]}`: a function, record or sequence of these pairs, no key twice
    Map(Vec<(Observed, Observed)>),
}

impl Observed {
    /// The value JSON `v` stands for
    pub fn parse(v: &Value) -> Result<Self, String> {
        Ok(match v {
            Value::Null => return Err("null is no TLA+ value".to_string()),
            Value::Bool(b) => Self::Bool(*b),
            Value::Number(n) => Self::Int(n.as_i64().ok_or_else(|| format!("{n} is not a 64-bit integer; TLA+ values here are integers"))?),
            Value::String(s) => Self::Text(s.clone()),
            Value::Array(xs) => Self::List(xs.iter().map(Self::parse).collect::<Result<_, _>>()?),
            Value::Object(m) => match m.iter().next() {
                Some((tag, inner)) if m.len() == 1 && is_tag(tag, inner) => Self::tagged(tag, inner)?,
                // any other key, `#` or not, is a record field or a function key, as is a tag's
                // name holding what the tag does not take: `check --json` writes the function
                // `"#set" :> 1` as `{"#set": 1}`
                _ => Self::Object(m.iter().map(|(k, v)| Ok((k.clone(), Self::parse(v)?))).collect::<Result<_, String>>()?),
            },
        })
    }

    fn tagged(tag: &str, inner: &Value) -> Result<Self, String> {
        let items = |what: &str| match inner {
            Value::Array(xs) => xs.iter().map(Self::parse).collect::<Result<Vec<_>, _>>(),
            _ => Err(format!("{what} takes an array")),
        };
        Ok(match tag {
            "#set" => Self::Set(distinct(items("#set")?)),
            "#tup" => Self::Tuple(items("#tup")?),
            "#map" => {
                let malformed = || "#map takes an array of [key, value] pairs".to_string();
                let Value::Array(pairs) = inner else { return Err(malformed()) };
                let mut out: Vec<(Observed, Observed)> = Vec::with_capacity(pairs.len());
                for p in pairs {
                    let Value::Array(kv) = p else { return Err(malformed()) };
                    let [k, v] = kv.as_slice() else { return Err(malformed()) };
                    let k = Self::parse(k)?;
                    if out.iter().any(|(o, _)| o.same(&k)) {
                        return Err(format!("#map gives the key {} twice", serde_json::to_string(&kv[0]).unwrap_or_default()));
                    }
                    out.push((k, Self::parse(v)?));
                }
                Self::Map(out)
            }
            "#bigint" => match inner {
                Value::String(s) => Self::Int(s.parse().map_err(|_| format!("#bigint {s} is not a 64-bit integer"))?),
                _ => return Err("#bigint takes a string of digits".to_string()),
            },
            _ => unreachable!("only tags reach here"),
        })
    }

    /// Whether two observed values say the same thing: sets, objects and maps compare in any
    /// order
    fn same(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Int(a), Self::Int(b)) => a == b,
            (Self::Bool(a), Self::Bool(b)) => a == b,
            (Self::Text(a), Self::Text(b)) => a == b,
            (Self::List(a), Self::List(b)) | (Self::Tuple(a), Self::Tuple(b)) => a.len() == b.len() && a.iter().zip(b).all(|(x, y)| x.same(y)),
            (Self::Set(a), Self::Set(b)) => paired(a, b, |x, y| x.same(y)),
            (Self::Object(a), Self::Object(b)) => paired(a, b, |(m, x), (n, y)| m == n && x.same(y)),
            (Self::Map(a), Self::Map(b)) => paired(a, b, |(j, x), (k, y)| j.same(k) && x.same(y)),
            _ => false,
        }
    }

    /// Whether the spec's value `v` is this value
    pub fn matches(&self, v: &Val) -> bool {
        match (self, v) {
            (Self::Int(a), Val::Int(b)) => a == b,
            (Self::Bool(a), Val::Bool(b)) => a == b,
            (Self::Text(a), Val::Str(b) | Val::Model(b)) => a == b,
            (Self::List(xs) | Self::Tuple(xs), Val::Seq(ys)) => xs.len() == ys.len() && xs.iter().zip(ys).all(|(x, y)| x.matches(y)),
            (Self::List(xs), Val::Fun(kv)) => on_one_to_n(xs, kv) || as_pairs(xs).is_some_and(|ps| map_matches(&ps, kv)),
            (Self::Tuple(xs), Val::Fun(kv)) => on_one_to_n(xs, kv),
            (Self::List(xs) | Self::Set(xs), Val::Set(ys)) => covers(xs, ys),
            (Self::Object(fs), Val::Rec(gs)) => paired(fs, gs, |(m, x), (n, v)| m == n && x.matches(v)),
            (Self::Object(fs), Val::Fun(kv)) => paired(fs, kv, |(m, x), (k, v)| key_text(k).as_deref() == Some(m) && x.matches(v)),
            (Self::Object(fs), Val::Seq(ys)) => paired(fs, &indexed(ys), |(m, x), (i, v)| *m == i.to_string() && x.matches(v)),
            (Self::Map(ps), Val::Fun(kv)) => map_matches(ps, kv),
            (Self::Map(ps), Val::Rec(gs)) => paired(ps, gs, |(pk, pv), (n, v)| matches!(pk, Self::Text(t) if t == n) && pv.matches(v)),
            (Self::Map(ps), Val::Seq(ys)) => paired(ps, &indexed(ys), |(pk, pv), (i, v)| matches!(pk, Self::Int(k) if k == i) && pv.matches(v)),
            _ => false,
        }
    }
}

/// Whether the one-key object `{tag: inner}` is an Informal Trace Format tag rather than a
/// record or function: a tag's name with what that tag takes, an array, or for `#bigint` a
/// string
fn is_tag(tag: &str, inner: &Value) -> bool {
    match tag {
        "#set" | "#tup" | "#map" => inner.is_array(),
        "#bigint" => inner.is_string(),
        _ => false,
    }
}

/// Whether the observed elements `xs`, repeats allowed, are the set `ys`: every element of
/// one matches an element of the other. Repeats are judged by the spec's elements, not by how
/// the log writes them, so `[[1, 2], [2, 1]]` is the set `{{1, 2}}` whose element both arrays
/// match
fn covers(xs: &[Observed], ys: &[Val]) -> bool {
    xs.len() >= ys.len() && ys.iter().all(|y| xs.iter().any(|x| x.matches(y))) && xs.iter().all(|x| ys.iter().any(|y| x.matches(y)))
}

/// `xs` without repeats, the first of each kept
fn distinct(xs: Vec<Observed>) -> Vec<Observed> {
    let mut out: Vec<Observed> = Vec::with_capacity(xs.len());
    for x in xs {
        if !out.iter().any(|o| o.same(&x)) {
            out.push(x);
        }
    }
    out
}

/// Whether the observed entries `obs`, no two the same, and the spec's `spec` pair up: as
/// many of each, every spec entry matching an observed one and every observed one a spec
/// entry, so one observed entry never stands for two
fn paired<A, B>(obs: &[A], spec: &[B], m: impl Fn(&A, &B) -> bool) -> bool {
    obs.len() == spec.len() && spec.iter().all(|b| obs.iter().any(|a| m(a, b))) && obs.iter().all(|a| spec.iter().any(|b| m(a, b)))
}

/// The elements of a sequence with their positions from 1
fn indexed(ys: &[Val]) -> Vec<(i64, &Val)> {
    ys.iter().enumerate().map(|(i, y)| (i as i64 + 1, y)).collect()
}

/// Whether `kv` is a function on exactly `1..n` whose value at `i + 1` is `xs[i]`
fn on_one_to_n(xs: &[Observed], kv: &[(Val, Val)]) -> bool {
    kv.len() == xs.len()
        && kv.iter().all(|(k, v)| match k {
            Val::Int(i) if (1..=xs.len() as i64).contains(i) => xs[*i as usize - 1].matches(v),
            _ => false,
        })
}

/// An array as `[key, value]` pairs, when every element is one and no key repeats
fn as_pairs(xs: &[Observed]) -> Option<Vec<(Observed, Observed)>> {
    let mut out: Vec<(Observed, Observed)> = Vec::with_capacity(xs.len());
    for x in xs {
        let Observed::List(kv) = x else { return None };
        let [k, v] = kv.as_slice() else { return None };
        if out.iter().any(|(o, _)| o.same(k)) {
            return None;
        }
        out.push((k.clone(), v.clone()));
    }
    Some(out)
}

/// Whether the function `kv` has exactly the pairs `ps`, no key twice
fn map_matches(ps: &[(Observed, Observed)], kv: &[(Val, Val)]) -> bool {
    paired(ps, kv, |(pk, pv), (k, v)| pk.matches(k) && pv.matches(v))
}

/// A function key as an object key prints it, as `Val::to_json` writes one
fn key_text(k: &Val) -> Option<String> {
    match k {
        Val::Int(i) => Some(i.to_string()),
        Val::Bool(b) => Some(if *b { "TRUE" } else { "FALSE" }.to_string()),
        Val::Str(s) | Val::Model(s) => Some(s.to_string()),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use serde_json::json;

    use super::*;

    const VARS: &[&str] = &["x", "msgs", "state"];
    const SLOTS: &[&str] = &["Send(p1,0)", "Send(p2,0)", "Recv"];

    fn obs(v: Value) -> Observed {
        Observed::parse(&v).expect("the value parses")
    }

    #[test]
    fn values_match_their_json_forms() {
        let fun = Val::Fun(vec![(Val::Model("k1"), Val::Int(1)), (Val::Model("k2"), Val::Model("NoVal"))]);
        // every decoded value matches the JSON the trace writes for it
        let all = [
            Val::Int(-3),
            Val::Bool(true),
            Val::Str("a"),
            Val::Model("m"),
            Val::Seq(vec![Val::Int(1), Val::Int(2)]),
            Val::Set(vec![Val::Int(2), Val::Int(1)]),
            Val::Rec(vec![("a", Val::Int(1)), ("b", Val::Bool(false))]),
            fun.clone(),
            Val::Fun(vec![(Val::Int(1), Val::Str("x"))]),
        ];
        for v in &all {
            assert!(obs(v.to_json()).matches(v), "{v:?}");
        }
        assert!(obs(json!({"k1": 1, "k2": "NoVal"})).matches(&fun));
        assert!(!obs(json!({"k1": 1, "k2": "v1"})).matches(&fun));
        assert!(!obs(json!({"k1": 1})).matches(&fun));
        // a set is any order and ignores duplicates; a sequence keeps its order
        let set = Val::Set(vec![Val::Int(1), Val::Int(2)]);
        assert!(obs(json!([2, 1, 2])).matches(&set));
        assert!(!obs(json!([1])).matches(&set));
        let seq = Val::Seq(vec![Val::Int(1), Val::Int(2)]);
        assert!(!obs(json!([2, 1])).matches(&seq));
        // the ITF tags pin the kind
        assert!(!obs(json!({"#set": [1, 2]})).matches(&seq));
        assert!(obs(json!({"#set": [2, 1]})).matches(&set));
        assert!(!obs(json!({"#tup": [1, 2]})).matches(&set));
        assert!(obs(json!({"#map": [[{"#tup": [1, 2]}, true]]})).matches(&Val::Fun(vec![(seq.clone(), Val::Bool(true))])));
        assert!(obs(json!({"#bigint": "-7"})).matches(&Val::Int(-7)));
        assert!(Observed::parse(&json!(1.5)).is_err());
        assert!(Observed::parse(&json!({"#map": [[1, 2], [1, 3]]})).is_err());

        // a function whose keys an object cannot hold is written as an array of pairs, and a
        // `#` key that is no tag is a key
        let tuple_keys = Val::Fun(vec![(seq.clone(), Val::Int(3))]);
        let hash_key = Val::Fun(vec![(Val::Str("#owner"), Val::Int(1))]);
        for v in [&tuple_keys, &hash_key] {
            assert!(obs(v.to_json()).matches(v), "{v:?} as {}", v.to_json());
        }

        // one observed entry never stands for two keys that print alike
        let twins = Val::Fun(vec![(Val::Model("a"), Val::Int(0)), (Val::Str("a"), Val::Int(0))]);
        assert!(!obs(json!({"a": 0, "b": 0})).matches(&twins));
        assert!(!obs(json!({"#map": [["a", 0], ["b", 0]]})).matches(&twins));

        // equal nested sets, objects and maps are one element whatever their order
        let nested = Val::Set(vec![Val::Set(vec![Val::Int(1), Val::Int(2)])]);
        assert!(obs(json!({"#set": [{"#set": [1, 2]}, {"#set": [2, 1]}]})).matches(&nested));
        let recs = Val::Set(vec![Val::Rec(vec![("a", Val::Int(1)), ("b", Val::Int(2))])]);
        assert!(obs(json!([{"a": 1, "b": 2}, {"b": 2, "a": 1}])).matches(&recs));
    }

    #[test]
    fn a_tag_holding_what_it_does_not_take_is_a_function_key() {
        // `check --json` writes `"#set" :> 123` as `{"#set": 123}`
        let fun = Val::Fun(vec![(Val::Str("#set"), Val::Int(123))]);
        assert!(obs(json!({"#set": 123})).matches(&fun));
        assert!(obs(json!({"#bigint": 7})).matches(&Val::Fun(vec![(Val::Str("#bigint"), Val::Int(7))])));
        assert!(obs(json!({"#tup": {"a": 1}})).matches(&Val::Fun(vec![(Val::Str("#tup"), Val::Rec(vec![("a", Val::Int(1))]))])));
        // with an array it is still the Informal Trace Format's set
        assert!(obs(json!({"#set": [1, 2]})).matches(&Val::Set(vec![Val::Int(2), Val::Int(1)])));
        assert!(!obs(json!({"#set": [1, 2]})).matches(&Val::Fun(vec![(Val::Str("#set"), Val::Seq(vec![Val::Int(1), Val::Int(2)]))])));
    }

    #[test]
    fn repeats_in_a_set_are_judged_by_the_spec_elements() {
        let one = Val::Set(vec![Val::Set(vec![Val::Int(1), Val::Int(2)])]);
        // both arrays are the set {1, 2}
        assert!(obs(json!([[1, 2], [2, 1]])).matches(&one));
        assert!(obs(json!({"#set": [[1, 2], [2, 1]]})).matches(&one));
        assert!(obs(json!([[1, 2]])).matches(&one));
        // every element of each must match one of the other
        assert!(!obs(json!([[1, 2], [1, 3]])).matches(&one));
        let two = Val::Set(vec![Val::Set(vec![Val::Int(1), Val::Int(2)]), Val::Set(vec![Val::Int(3)])]);
        assert!(!obs(json!([[1, 2], [2, 1]])).matches(&two));
        assert!(obs(json!([[3], [2, 1], [1, 2]])).matches(&two));
    }

    #[test]
    fn lines_resolve_against_the_spec_names() {
        let raw = RawLog::parse("{\"x\": 1, \"action\": \"Send\"}\n\n{\"state\": {\"x\": 2}}\n{\"msgs\": [], \"action\": \"Recv\"}\n").expect("parses");
        // with a variable named `state`, an envelope is a flat line
        let flat = raw.resolve(VARS, SLOTS).expect("resolves");
        assert_eq!(flat.steps[1].vars[0].var, 2);
        let vars = &["x", "msgs"];
        let log = raw.resolve(vars, SLOTS).expect("resolves");
        assert_eq!(log.steps.len(), 3);
        assert_eq!(log.steps[0].line, 1);
        assert_eq!(log.steps[0].action.as_ref().map(|a| a.slots.clone()), Some(vec![0, 1]));
        assert_eq!(log.steps[1].line, 3);
        assert_eq!(log.steps[1].vars[0].var, 0);
        assert_eq!(log.steps[2].action.as_ref().map(|a| a.slots.clone()), Some(vec![2]));

        let bad = RawLog::parse("{\"x\": 1}\n{\"y\": 2}\n").expect("parses").resolve(vars, SLOTS).expect_err("y is unknown");
        assert_eq!(bad.line, Some(2));
        assert!(bad.message.contains("unknown variable y"), "{bad}");
        let bad = RawLog::parse("{\"x\": 1, \"action\": \"Nope\"}").expect("parses").resolve(vars, SLOTS).expect_err("Nope is unknown");
        assert!(bad.message.contains("Send, Recv"), "{bad}");
        let call = RawLog::parse("{\"action\": \"Send(p2,0)\"}").expect("parses").resolve(vars, SLOTS).expect("a call names its slot");
        assert_eq!(call.steps[0].action.as_ref().map(|a| a.slots.clone()), Some(vec![1]));

        assert_eq!(RawLog::parse("{\"x\": 1}\n[1]\n").expect_err("not an object").line, Some(2));
        assert_eq!(RawLog::parse("{\"x\": 1}\n\n{\"x\": \n").expect_err("malformed").line, Some(3));
        assert_eq!(RawLog::parse("\n\n").expect_err("empty").line, None);
    }

    #[test]
    fn json_array_logs_parse_compact_and_multiline() {
        let vars = &["x", "msgs"];
        let compact = RawLog::parse(r#"[{"x": 1, "action": "Send"}, {"state": {"x": 2}, "action": "Recv"}]"#)
            .expect("compact array parses");
        let log = compact.resolve(vars, SLOTS).expect("resolves");
        assert_eq!(log.steps.len(), 2);
        assert_eq!(log.steps[0].line, 1);
        assert_eq!(log.steps[0].vars[0].var, 0);
        assert_eq!(log.steps[0].action.as_ref().map(|a| a.slots.clone()), Some(vec![0, 1]));
        assert_eq!(log.steps[1].line, 2);
        assert_eq!(log.steps[1].vars[0].var, 0);
        assert_eq!(log.steps[1].action.as_ref().map(|a| a.slots.clone()), Some(vec![2]));

        let pretty = RawLog::parse(
            "  [\n  {\n    \"x\": 0\n  },\n  {\n    \"x\": 1,\n    \"msgs\": []\n  }\n]\n",
        )
        .expect("multiline array parses");
        let log = pretty.resolve(vars, SLOTS).expect("resolves");
        assert_eq!(log.steps.len(), 2);
        assert_eq!(log.steps[0].line, 1);
        assert_eq!(log.steps[1].line, 2);
        assert_eq!(log.steps[1].vars.len(), 2);

        // empty array, non-object element, and malformed array all report clear errors
        assert_eq!(RawLog::parse("[]").expect_err("empty array").line, None);
        assert_eq!(RawLog::parse("  [  \n ] ").expect_err("empty whitespace array").line, None);
        let non_obj = RawLog::parse(r#"[{"x": 1}, 42]"#).expect_err("non-object element");
        assert_eq!(non_obj.line, Some(2));
        assert!(non_obj.message.contains("expected a JSON object, found a number"), "{non_obj}");
        let bad_syntax = RawLog::parse("[\n  {\"x\": 1},\n  {\"x\": }\n]").expect_err("malformed array");
        assert_eq!(bad_syntax.line, Some(3));
        assert!(bad_syntax.message.contains("malformed JSON"), "{bad_syntax}");
    }

    #[test]
    fn envelope_ignores_extra_metadata_while_flat_rejects_unknown_keys() {
        let vars = &["x", "msgs"];
        // envelope allows timestamps, trace IDs, step numbers, and null action
        let raw = RawLog::parse(
            r#"[
                {"state": {"x": 1}, "timestamp": "2026-01-01T00:00:00Z", "trace_id": "abc", "action": null},
                {"state": {"x": 2, "msgs": []}, "action": "Send", "step": 1}
            ]"#,
        )
        .expect("parses");
        let log = raw.resolve(vars, SLOTS).expect("envelope metadata ignored");
        assert_eq!(log.steps.len(), 2);
        assert!(log.steps[0].action.is_none());
        assert!(log.steps[0].vars[0].value.matches(&Val::Int(1)));
        assert_eq!(log.steps[1].action.as_ref().map(|a| a.name.as_str()), Some("Send"));
        assert!(log.steps[1].vars[0].value.matches(&Val::Int(2)));

        // top-level spec variable or mistyped `Action` on an envelope is rejected
        let misplaced = RawLog::parse(r#"{"state": {"x": 1}, "x": 999}"#)
            .expect("parses")
            .resolve(vars, SLOTS)
            .expect_err("spec variable outside state is rejected");
        assert!(misplaced.message.contains("outside \"state\""), "{misplaced}");
        let bad_action_case = RawLog::parse(r#"{"state": {"x": 1}, "Action": "Send"}"#)
            .expect("parses")
            .resolve(vars, SLOTS)
            .expect_err("mistyped Action is rejected");
        assert!(bad_action_case.message.contains("use \"action\""), "{bad_action_case}");

        // unknown variable inside envelope's `state` is still rejected
        let bad_env = RawLog::parse(r#"{"state": {"y": 1}, "timestamp": 123}"#)
            .expect("parses")
            .resolve(vars, SLOTS)
            .expect_err("y is unknown inside state");
        assert!(bad_env.message.contains("unknown variable y"), "{bad_env}");

        // non-object `state` when spec has no variable `state` is rejected as flat
        let bad_state = RawLog::parse(r#"{"state": 1, "x": 2}"#)
            .expect("parses")
            .resolve(vars, SLOTS)
            .expect_err("non-object state is not an envelope");
        assert!(bad_state.message.contains("unknown variable state"), "{bad_state}");

        // flat observation rejects extra non-spec keys (catches typos)
        let bad_flat = RawLog::parse(r#"{"x": 1, "timestamp": 123}"#)
            .expect("parses")
            .resolve(vars, SLOTS)
            .expect_err("flat rejects unknown keys");
        assert!(bad_flat.message.contains("unknown variable timestamp"), "{bad_flat}");

        // flat observation accepts `"action": null` when spec has no variable named `action`
        let null_act = RawLog::parse(r#"{"x": 1, "action": null}"#)
            .expect("parses")
            .resolve(vars, SLOTS)
            .expect("null action is ignored");
        assert!(null_act.steps[0].action.is_none());

        // when spec has a variable named `action`, `"action": null` is still rejected as a variable value
        let vars_with_action = &["x", "action"];
        let err = RawLog::parse(r#"{"x": 1, "action": null}"#)
            .expect("parses")
            .resolve(vars_with_action, SLOTS)
            .expect_err("null is not a TLA+ value for variable action");
        assert!(err.message.contains("variable action: null is no TLA+ value"), "{err}");
    }
}
