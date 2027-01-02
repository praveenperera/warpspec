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

use std::{
    fmt, format,
    string::{String, ToString},
    vec,
    vec::Vec,
};

use serde_json::Value;

/// A line of the log that did not parse, or names what the spec lacks
#[derive(Debug, Clone, PartialEq, Eq, serde::Deserialize, serde::Serialize)]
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
    LogError {
        line: Some(line),
        message: message.into(),
    }
}

/// One observation of the log as JSON gave it, before the spec's names resolve it
#[derive(Debug, Clone)]
struct RawLine {
    /// The 1-based line of a JSON Lines log, or 1-based element number in a JSON array log
    line: usize,
    fields: serde_json::Map<String, Value>,
}

/// The log's observations as JSON objects; blank lines in JSON Lines are skipped while keeping
/// the file's line numbering
#[derive(Debug, Clone)]
pub struct RawLog {
    lines: Vec<RawLine>,
}

impl RawLog {
    /// Reads `text` as either a single top-level JSON array of JSON objects (`[{...}, ...]`)
    /// or JSON Lines (each non-blank line one JSON object)
    pub fn parse(text: &str) -> Result<Self, LogError> {
        let trimmed = text.trim();
        if trimmed.is_empty() {
            return Err(LogError {
                line: None,
                message: "the log holds no observations".to_string(),
            });
        }
        if trimmed.starts_with('[') {
            let items = match serde_json::from_str::<Value>(text) {
                Ok(Value::Array(items)) => items,
                Ok(other) => {
                    return Err(at(
                        1,
                        format!("expected a JSON array, found {}", kind_of(&other)),
                    ));
                }
                Err(e) => return Err(at(e.line().max(1), format!("malformed JSON: {e}"))),
            };
            if items.is_empty() {
                return Err(LogError {
                    line: None,
                    message: "the log holds no observations".to_string(),
                });
            }
            let mut lines = Vec::with_capacity(items.len());
            for (i, item) in items.into_iter().enumerate() {
                let pos = i + 1;
                match item {
                    Value::Object(fields) => lines.push(RawLine { line: pos, fields }),
                    other => {
                        return Err(at(
                            pos,
                            format!("expected a JSON object, found {}", kind_of(&other)),
                        ));
                    }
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
                Ok(other) => {
                    return Err(at(
                        line,
                        format!("expected a JSON object, found {}", kind_of(&other)),
                    ));
                }
                Err(e) => return Err(at(line, format!("malformed JSON: {e}"))),
            }
        }
        if lines.is_empty() {
            return Err(LogError {
                line: None,
                message: "the log holds no observations".to_string(),
            });
        }
        Ok(Self { lines })
    }

    /// Reads each line against the spec's variables (`vars`, in `decode_var` order) and the
    /// action of each slot (`slots`)
    pub fn resolve(&self, vars: &[&str], slots: &[&str]) -> Result<Log, LogError> {
        let steps = self
            .lines
            .iter()
            .map(|l| Observation::resolve(l, vars, slots))
            .collect::<Result<_, _>>()?;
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
    /// Whether this numbered action matches the observation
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
        let envelope =
            !has_var("state") && matches!(raw.fields.get("state"), Some(Value::Object(_)));
        let (assigned, action) = if envelope {
            for k in raw.fields.keys() {
                if k == "state" || k == "action" {
                    continue;
                }
                if k.eq_ignore_ascii_case("action") {
                    return Err(at(
                        line,
                        format!(
                            "unknown envelope key {k}; use \"action\" to filter by action name"
                        ),
                    ));
                }
                if has_var(k) {
                    return Err(at(
                        line,
                        format!(
                            "spec variable {k} sits outside \"state\" in an envelope observation; move it inside \"state\""
                        ),
                    ));
                }
            }
            let Some(Value::Object(state)) = raw.fields.get("state") else {
                unreachable!("checked above")
            };
            (state.iter().collect::<Vec<_>>(), raw.fields.get("action"))
        } else {
            let action = if has_var("action") {
                None
            } else {
                raw.fields.get("action")
            };
            (
                raw.fields
                    .iter()
                    .filter(|(k, _)| has_var(k) || *k != "action")
                    .collect(),
                action,
            )
        };

        let mut obs = Vec::with_capacity(assigned.len());
        for (name, v) in assigned {
            let Some(var) = vars.iter().position(|n| n == name) else {
                return Err(at(
                    line,
                    format!(
                        "unknown variable {name}; the spec's variables are {}",
                        vars.join(", ")
                    ),
                ));
            };
            let value =
                Observed::parse(v).map_err(|e| at(line, format!("variable {name}: {e}")))?;
            obs.push(VarObs {
                var,
                value,
                raw: v.clone(),
            });
        }
        obs.sort_by_key(|o| o.var);

        let action = match action {
            None | Some(Value::Null) => None,
            Some(Value::String(name)) => {
                let matching: Vec<u32> = slots
                    .iter()
                    .enumerate()
                    .filter(|(_, s)| **s == name || op_name(s) == name)
                    .map(|(k, _)| u32::try_from(k).map_err(|_| at(line, "too many action slots")))
                    .collect::<Result<_, _>>()?;
                if matching.is_empty() {
                    let mut known: Vec<&str> = Vec::new();
                    for op in slots.iter().map(|s| op_name(s)) {
                        if !known.contains(&op) {
                            known.push(op);
                        }
                    }
                    return Err(at(
                        line,
                        format!(
                            "unknown action {name}; the spec's actions are {}",
                            known.join(", ")
                        ),
                    ));
                }
                Some(ActionFilter {
                    name: name.clone(),
                    slots: matching,
                })
            }
            Some(other) => {
                return Err(at(
                    line,
                    format!("the action must be a string, found {}", kind_of(other)),
                ));
            }
        };
        Ok(Self {
            line,
            vars: obs,
            action,
        })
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
    /// `{"#set": [...]}`: a set, retaining ambiguous repeats until matching
    Set(Vec<Observed>),
    /// An object: a record, or a function whose keys print as the object's keys (integers in
    /// decimal, Booleans as `TRUE` and `FALSE`, strings and model values as themselves)
    Object(Vec<(String, Observed)>),
    /// `{"#map": [[k, v], ...]}`: each pair names a distinct function entry
    Map(Vec<(Observed, Observed)>),
}

impl Observed {
    /// The value JSON `v` stands for
    pub fn parse(v: &Value) -> Result<Self, String> {
        Ok(match v {
            Value::Null => return Err("null is no TLA+ value".to_string()),
            Value::Bool(b) => Self::Bool(*b),
            Value::Number(n) => Self::Int(n.as_i64().ok_or_else(|| {
                format!("{n} is not a 64-bit integer; TLA+ values here are integers")
            })?),
            Value::String(s) => Self::Text(s.clone()),
            Value::Array(xs) => Self::List(xs.iter().map(Self::parse).collect::<Result<_, _>>()?),
            Value::Object(m) => match m.iter().next() {
                Some((tag, inner)) if m.len() == 1 && is_tag(tag, inner) => {
                    Self::tagged(tag, inner)?
                }
                // any other key, `#` or not, is a record field or a function key, as is a tag's
                // name holding what the tag does not take: `check --json` writes the function
                // `"#set" :> 1` as `{"#set": 1}`
                _ => Self::Object(
                    m.iter()
                        .map(|(k, v)| Ok((k.clone(), Self::parse(v)?)))
                        .collect::<Result<_, String>>()?,
                ),
            },
        })
    }

    fn tagged(tag: &str, inner: &Value) -> Result<Self, String> {
        let items = |what: &str| match inner {
            Value::Array(xs) => xs.iter().map(Self::parse).collect::<Result<Vec<_>, _>>(),
            _ => Err(format!("{what} takes an array")),
        };
        Ok(match tag {
            "#set" => Self::Set(items("#set")?),
            "#tup" => Self::Tuple(items("#tup")?),
            "#map" => {
                let malformed = || "#map takes an array of [key, value] pairs".to_string();
                let Value::Array(pairs) = inner else {
                    return Err(malformed());
                };
                let mut out: Vec<(Observed, Observed)> = Vec::with_capacity(pairs.len());
                for p in pairs {
                    let Value::Array(kv) = p else {
                        return Err(malformed());
                    };
                    let [k, v] = kv.as_slice() else {
                        return Err(malformed());
                    };
                    let k = Self::parse(k)?;
                    if k.unambiguous() && out.iter().any(|(o, _)| o.same(&k)) {
                        return Err(format!(
                            "#map gives the key {} twice",
                            serde_json::to_string(&kv[0]).unwrap_or_default()
                        ));
                    }
                    out.push((k, Self::parse(v)?));
                }
                Self::Map(out)
            }
            "#bigint" => match inner {
                Value::String(s) => Self::Int(
                    s.parse()
                        .map_err(|_| format!("#bigint {s} is not a 64-bit integer"))?,
                ),
                _ => return Err("#bigint takes a string of digits".to_string()),
            },
            _ => unreachable!("only tags reach here"),
        })
    }

    // only reject duplicate keys before matching when they denote a single TLA+ value.
    // for instance, a string and a model value can have the same JSON spelling
    fn unambiguous(&self) -> bool {
        match self {
            Self::Int(_) | Self::Bool(_) => true,
            Self::Text(_) | Self::List(_) | Self::Object(_) => false,
            Self::Tuple(xs) | Self::Set(xs) => xs.iter().all(Self::unambiguous),
            Self::Map(ps) => ps.iter().all(|(k, v)| k.unambiguous() && v.unambiguous()),
        }
    }

    /// Whether two observed values say the same thing: sets, objects and maps compare in any
    /// order
    fn same(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Int(a), Self::Int(b)) => a == b,
            (Self::Bool(a), Self::Bool(b)) => a == b,
            (Self::Text(a), Self::Text(b)) => a == b,
            (Self::List(a), Self::List(b)) | (Self::Tuple(a), Self::Tuple(b)) => {
                a.len() == b.len() && a.iter().zip(b).all(|(x, y)| x.same(y))
            }
            (Self::Set(a), Self::Set(b)) => {
                // these are unambiguous map keys, so repeats denote the same member
                a.iter().all(|x| b.iter().any(|y| x.same(y)))
                    && b.iter().all(|y| a.iter().any(|x| x.same(y)))
            }
            (Self::Object(a), Self::Object(b)) => {
                paired(Pairing::Exact, a, b, |(m, x), (n, y)| m == n && x.same(y))
            }
            (Self::Map(a), Self::Map(b)) => paired(Pairing::Exact, a, b, |(j, x), (k, y)| {
                j.same(k) && x.same(y)
            }),
            _ => false,
        }
    }

    /// Whether the spec's value `v` is this value
    pub fn matches(&self, v: &Actual) -> bool {
        match (self, v) {
            (Self::Int(a), Actual::Int(b)) => a == b,
            (Self::Bool(a), Actual::Bool(b)) => a == b,
            (Self::Text(a), Actual::Text(b)) => a == b,
            (Self::List(xs) | Self::Tuple(xs), Actual::Seq(ys)) => {
                xs.len() == ys.len() && xs.iter().zip(ys).all(|(x, y)| x.matches(y))
            }
            (Self::List(xs), Actual::Fun(kv)) => {
                on_one_to_n(xs, kv) || as_pairs(xs).is_some_and(|ps| map_matches(&ps, kv))
            }
            // the interpreter gives a function on strings as a record whatever its keys, where a
            // compiled engine gives one whose keys are not names as a function, so `[[k, v]]`
            // pairs must mean the same against either
            (Self::List(xs), Actual::Rec(gs)) => as_pairs(xs).is_some_and(|ps| {
                paired(Pairing::Exact, &ps, gs, |(pk, pv), (n, v)| {
                    matches!(pk, Self::Text(t) if t == n) && pv.matches(v)
                })
            }),
            (Self::Tuple(xs), Actual::Fun(kv)) => on_one_to_n(xs, kv),
            (Self::List(xs) | Self::Set(xs), Actual::Set(ys)) => {
                paired(Pairing::Set, xs, ys, |x, y| x.matches(y))
            }
            (Self::Object(fs), Actual::Rec(gs)) => {
                paired(Pairing::Exact, fs, gs, |(m, x), (n, v)| {
                    m == n && x.matches(v)
                })
            }
            (Self::Object(fs), Actual::Fun(kv)) => {
                paired(Pairing::Exact, fs, kv, |(m, x), (k, v)| {
                    key_text(k).as_deref() == Some(m) && x.matches(v)
                })
            }
            (Self::Object(fs), Actual::Seq(ys)) => {
                paired(Pairing::Exact, fs, &indexed(ys), |(m, x), (i, v)| {
                    *m == i.to_string() && x.matches(v)
                })
            }
            (Self::Map(ps), Actual::Fun(kv)) => map_matches(ps, kv),
            (Self::Map(ps), Actual::Rec(gs)) => {
                paired(Pairing::Exact, ps, gs, |(pk, pv), (n, v)| {
                    matches!(pk, Self::Text(t) if t == n) && pv.matches(v)
                })
            }
            (Self::Map(ps), Actual::Seq(ys)) => {
                paired(Pairing::Exact, ps, &indexed(ys), |(pk, pv), (i, v)| {
                    matches!(pk, Self::Int(k) if k == i) && pv.matches(v)
                })
            }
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

enum Pairing {
    Exact,
    Set,
}

/// Assign each actual entry a distinct occurrence, allowing only matching repeats in sets
fn paired<A, B>(mode: Pairing, obs: &[A], spec: &[B], m: impl Fn(&A, &B) -> bool) -> bool {
    if obs.len() < spec.len() || (matches!(mode, Pairing::Exact) && obs.len() != spec.len()) {
        return false;
    }
    let mut adj = vec![Vec::new(); spec.len()];
    for (i, a) in obs.iter().enumerate() {
        let mut found = false;
        for (j, b) in spec.iter().enumerate() {
            if m(a, b) {
                adj[j].push(i);
                found = true;
            }
        }
        if !found {
            return false;
        }
    }
    fn augment(
        u: usize,
        adj: &[Vec<usize>],
        seen: &mut [bool],
        matched: &mut [Option<usize>],
    ) -> bool {
        for &v in &adj[u] {
            if seen[v] {
                continue;
            }
            seen[v] = true;
            if matched[v].is_none_or(|prev| augment(prev, adj, seen, matched)) {
                matched[v] = Some(u);
                return true;
            }
        }
        false
    }
    let mut matched: Vec<Option<usize>> = vec![None; obs.len()];
    for u in 0..spec.len() {
        let mut seen = vec![false; obs.len()];
        if !augment(u, &adj, &mut seen, &mut matched) {
            return false;
        }
    }
    true
}

/// The elements of a sequence with their positions from 1
fn indexed(ys: &[Actual]) -> Vec<(i64, &Actual)> {
    ys.iter()
        .enumerate()
        .map(|(i, y)| (i as i64 + 1, y))
        .collect()
}

/// Whether `kv` is a function on exactly `1..n` whose value at `i + 1` is `xs[i]`
fn on_one_to_n(xs: &[Observed], kv: &[(Actual, Actual)]) -> bool {
    kv.len() == xs.len()
        && kv.iter().all(|(k, v)| match k {
            Actual::Int(i) if (1..=xs.len() as i64).contains(i) => xs[*i as usize - 1].matches(v),
            _ => false,
        })
}

/// An array as `[key, value]` pairs, leaving ambiguous keys for one-to-one matching
fn as_pairs(xs: &[Observed]) -> Option<Vec<(Observed, Observed)>> {
    let mut out: Vec<(Observed, Observed)> = Vec::with_capacity(xs.len());
    for x in xs {
        let Observed::List(kv) = x else { return None };
        let [k, v] = kv.as_slice() else { return None };
        out.push((k.clone(), v.clone()));
    }
    Some(out)
}

/// Whether the function `kv` has exactly the pairs `ps`, no key twice
fn map_matches(ps: &[(Observed, Observed)], kv: &[(Actual, Actual)]) -> bool {
    paired(Pairing::Exact, ps, kv, |(pk, pv), (k, v)| {
        pk.matches(k) && pv.matches(v)
    })
}

/// A function key as an object key prints it, as a trace writes one
fn key_text(k: &Actual) -> Option<String> {
    match k {
        Actual::Int(i) => Some(i.to_string()),
        Actual::Bool(b) => Some(if *b { "TRUE" } else { "FALSE" }.to_string()),
        Actual::Text(s) => Some(s.to_string()),
        _ => None,
    }
}

/// How a check failed on a matching path
#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum FailedCheck {
    /// A state invariant
    #[serde(rename = "invariant")]
    Invariant,
    /// An initial-state property
    #[serde(rename = "initial-state property")]
    Initial,
    /// A property of a step
    #[serde(rename = "action property")]
    Action,
    /// A state invariant whose evaluation raised an error TLC raises too
    #[serde(rename = "invariant evaluation error")]
    InvariantError,
    /// A property whose evaluation raised an error TLC raises too
    #[serde(rename = "property evaluation error")]
    PropertyError,
}

impl FailedCheck {
    /// The failure in a conformance report
    pub fn label(self) -> &'static str {
        match self {
            Self::Invariant => "invariant",
            Self::Initial => "initial-state property",
            Self::Action => "action property",
            Self::InvariantError => "invariant evaluation error",
            Self::PropertyError => "property evaluation error",
        }
    }
}

/// A decoded variable with the distinctions that JSON alone loses
#[derive(Debug)]
pub enum Actual {
    Int(i64),
    Bool(bool),
    Text(String),
    Set(Vec<Self>),
    Seq(Vec<Self>),
    Rec(Vec<(String, Self)>),
    Fun(Vec<(Self, Self)>),
}

impl Observation {
    /// The variables as written in the log, for a mismatch report
    pub fn expected(&self, vars: &[String]) -> Value {
        let values: serde_json::Map<_, _> = self
            .vars
            .iter()
            .map(|v| (vars[v.var].clone(), v.raw.clone()))
            .collect();
        serde_json::json!({"vars":values,"action":self.action.as_ref().map(|a| &a.name)})
    }
}

/// Report an action the first observation names, none when it names none: that observation
/// is matched against Init's states, so no step and no action leads to it
pub fn first_action_note(first: &Observation) -> Option<String> {
    first.action.as_ref().map(|a| {
        format!(
            "log line {} names action {}, which is not checked against Init",
            first.line, a.name
        )
    })
}

/// Report a check that fails on only some consistent paths
pub fn undecidable_note(kind: FailedCheck, name: &str, multiple_checks: bool) -> String {
    let caveat = if multiple_checks {
        " (each violating path stops at its first failure, so later checks along those paths are not separately evaluated)"
    } else {
        ""
    };
    let label = kind.label();
    let (joins, elsewhere) = match kind {
        FailedCheck::Invariant | FailedCheck::Initial | FailedCheck::Action => (
            " ",
            "holds on some spec behaviors consistent with the log and is violated on others",
        ),
        FailedCheck::InvariantError | FailedCheck::PropertyError => (
            " in ",
            "occurs on some spec behaviors consistent with the log and not on others",
        ),
    };
    format!(
        "undecidable check: {label}{joins}{name} {elsewhere}{caveat}; observe more variables or lower --hidden to decide it"
    )
}

/// Name a temporal PROPERTY in a failure: a finite log checks only that its state predicates
/// evaluate
pub fn temporal_property(name: &str) -> String {
    format!("temporal property {}", name.trim())
}

/// Say that a conforming log left successors aside that could not be computed
pub fn raised_note(why: &str) -> String {
    let why = why.trim_end_matches('.');
    format!("{why}; the log conforms without what this leaves out")
}

/// Explain why one witness cannot represent every failing path
pub fn mixed_violation_note(obs_line: usize, failures: &[(FailedCheck, String)]) -> String {
    let names: Vec<String> = failures
        .iter()
        .map(|(kind, name)| match kind {
            FailedCheck::Invariant | FailedCheck::Initial | FailedCheck::Action => {
                format!("{} {name}", kind.label())
            }
            FailedCheck::InvariantError | FailedCheck::PropertyError => {
                format!("{} in {name}", kind.label())
            }
        })
        .collect();
    format!(
        "every spec behavior consistent with the log up to log line {obs_line} fails a check, though different consistent behaviors have different first failures ({}); the reported violation is one witness",
        names.join(", ")
    )
}

#[cfg(test)]
mod tests {
    use super::{Actual::*, Observation, Observed, RawLine};
    use serde_json::json;
    use std::{borrow::ToOwned, format, vec};

    #[test]
    fn tagged_sets_keep_ambiguous_members_until_matching() {
        let texts = Observed::parse(&json!({"#set": ["a", "a"]})).unwrap();
        assert!(texts.matches(&Set(vec![Text("a".into()), Text("a".into())])));
        let lists = Observed::parse(&json!({"#set": [[1], [1]]})).unwrap();
        assert!(lists.matches(&Set(vec![Seq(vec![Int(1)]), Set(vec![Int(1)])])));
        let ints = Observed::parse(&json!({"#set": [1, 1]})).unwrap();
        assert!(ints.matches(&Set(vec![Int(1)])));
        assert!(
            Observed::parse(&json!({"#map": [
                [{"#set": [1, 1]}, true], [{"#set": [1]}, false]
            ]}))
            .is_err()
        );
    }

    #[test]
    fn an_unknown_action_lists_each_operator_once_in_slot_order() {
        let raw = RawLine {
            line: 3,
            fields: serde_json::Map::from_iter([("action".to_owned(), json!("Stop"))]),
        };
        let slots = ["Send(1)", "Recv(1)", "Send(2)", "Recv(2)"];
        let error = Observation::resolve(&raw, &["x"], &slots).unwrap_err();
        assert!(
            format!("{error}").ends_with("the spec's actions are Send, Recv"),
            "{error}"
        );
    }

    #[test]
    fn each_actual_member_needs_its_own_occurrence() {
        let actual = Set(vec![Text("a".into()), Text("a".into()), Text("b".into())]);
        for (items, expected) in [
            (json!(["a", "b", "b"]), false),
            (json!(["b", "a", "a"]), true),
            (json!(["b", "a", "a", "c"]), false),
            (json!(["b", "a", "a", "b"]), true),
        ] {
            for value in [items.clone(), json!({"#set":items})] {
                assert_eq!(Observed::parse(&value).unwrap().matches(&actual), expected);
            }
        }
        let actual = Set(vec![Seq(vec![Int(1)]), Set(vec![Int(1)])]);
        let value = json!([[1], {"#tup":[1]}]);
        assert!(Observed::parse(&value).unwrap().matches(&actual));
    }

    #[test]
    fn map_keys_need_distinct_matches_even_when_arrays_are_ambiguous() {
        let observed = Observed::parse(&json!({"#map": [
            [[1], true], [{"#tup": [1]}, true], [[2], true]
        ]}))
        .unwrap();
        let entry = |key| (key, Bool(true));
        let sequence = |i| Seq(vec![Int(i)]);
        let set = |i| Set(vec![Int(i)]);
        // the first key must leave the sequence for the explicit tuple
        assert!(observed.matches(&Fun(vec![
            entry(sequence(1)),
            entry(set(1)),
            entry(sequence(2))
        ])));
        // both keys for 1 now need the same entry, even though each side covers the other
        assert!(!observed.matches(&Fun(vec![
            entry(sequence(1)),
            entry(set(2)),
            entry(sequence(2))
        ])));
    }

    #[test]
    fn pairs_on_string_keys_match_a_record_and_a_function_alike() {
        let rec = |k: &str| Rec(vec![(k.into(), Int(1))]);
        let fun = |k: &str| Fun(vec![(Text(k.into()), Int(1))]);
        for key in ["a-b", "#set", "", "1"] {
            for value in [
                json!([[key, 1]]),
                json!({ key: 1 }),
                json!({"#map": [[key, 1]]}),
            ] {
                let observed = Observed::parse(&value).unwrap();
                assert!(observed.matches(&rec(key)), "{value} against a record");
                assert!(observed.matches(&fun(key)), "{value} against a function");
            }
            // one entry cannot pair with two occurrences
            let twice = Observed::parse(&json!([[key, 1], [key, 1]])).unwrap();
            assert!(!twice.matches(&rec(key)), "{key} twice against a record");
            assert!(!twice.matches(&fun(key)), "{key} twice against a function");
        }
    }
}
