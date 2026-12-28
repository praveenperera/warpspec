//! Parses the counterexample a `warpspec check --json` report carries into a typed trace,
//! rejecting a report whose trace is malformed before any oracle sees it

use std::collections::BTreeMap;
use std::fmt;

use serde_json::Value;

/// One state of a trace: each variable's value as TLA+ text, as warpspec prints it
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct State {
    vars: BTreeMap<String, String>,
}

impl State {
    /// A state from variable names and TLA+ value texts; `None` when it has no variables
    pub fn new(vars: BTreeMap<String, String>) -> Option<Self> {
        (!vars.is_empty()).then_some(Self { vars })
    }

    /// Each variable and its TLA+ value text, by name
    pub fn vars(&self) -> &BTreeMap<String, String> {
        &self.vars
    }
}

/// The action warpspec names for the step into a state
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Action {
    /// The first state, which comes from the initial predicate
    Initial,
    /// A step, named as warpspec prints it, such as `Next` or `Send(p1,0)`
    Named(String),
}

impl fmt::Display for Action {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Initial => f.write_str("Initial predicate"),
            Self::Named(name) => f.write_str(name),
        }
    }
}

/// A state and the action that led to it
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Step {
    pub action: Action,
    pub state: State,
}

/// What the last state of a safety trace witnesses
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Witness {
    /// The last state falsifies this invariant
    Invariant(String),
    /// Evaluating this invariant in the last state is an error
    InvariantError(String),
    /// The last state has no successor
    Deadlock,
    /// Evaluating the named invariant in the last state, or with none computing one of its
    /// successors (by the named action, when the report names one), went past warpspec's
    /// state encoding or raised an error there. TLC shares no encoding, so only the path to
    /// the last state is checked
    Overflow {
        invariant: Option<String>,
        action: Option<String>,
    },
}

impl Witness {
    /// Whether this is an invariant violation or a deadlock, the failures a manifest's
    /// `safety failure` or `deadlock failure` records
    fn is_safety(&self) -> bool {
        matches!(self, Self::Invariant(_) | Self::Deadlock)
    }
}

impl fmt::Display for Witness {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Invariant(name) => write!(f, "invariant {name}"),
            Self::InvariantError(name) => write!(f, "evaluation error in {name}"),
            Self::Deadlock => f.write_str("deadlock"),
            Self::Overflow {
                invariant: Some(name),
                ..
            } => write!(f, "encoding overflow in {name}"),
            Self::Overflow {
                invariant: None,
                action: Some(action),
            } => write!(f, "encoding overflow computing a successor by {action}"),
            Self::Overflow {
                invariant: None,
                action: None,
            } => f.write_str("encoding overflow computing a successor"),
        }
    }
}

/// How the search that printed a trace treats the failing states before its end
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Search {
    /// It stops at the first failure, as TLC does, so every state before the last passes
    /// every check
    FirstFailure,
    /// It goes on past failing states (`--continue`), so a state before the last may fail
    /// an invariant or property; it is still expanded
    Continue,
}

/// A finite counterexample: an initial state, then one step per state after it
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SafetyTrace {
    pub witness: Witness,
    pub search: Search,
    /// Never empty; the first step is [`Action::Initial`] and no other is
    pub steps: Vec<Step>,
}

/// Which failure TLC must report at the end of a finite path
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PrefixKind {
    /// A step violates an implied action
    Action,
    /// No continuation can satisfy the temporal property
    SafetyTemporal,
}

/// A finite path said to violate a property whatever follows it
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PropertyPrefix {
    pub kind: PrefixKind,
    pub property: String,
    /// Never empty; the first step is [`Action::Initial`] and no other is
    pub steps: Vec<Step>,
}

/// The step that closes a lasso's cycle, from its last state back to its first
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Closing {
    /// The cycle is one state that repeats forever
    Stutter,
    /// A step named as warpspec prints it
    Named(String),
}

/// An infinite counterexample: the stem, then the cycle repeated forever
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Lasso {
    /// The temporal property the lasso violates
    pub property: String,
    /// The states before the cycle; may be empty
    pub stem: Vec<Step>,
    /// Never empty; one state exactly when `closing` is [`Closing::Stutter`]
    pub cycle: Vec<Step>,
    pub closing: Closing,
}

impl Lasso {
    /// Every state of the lasso in order, the stem's then the cycle's
    pub fn steps(&self) -> impl Iterator<Item = &Step> {
        self.stem.iter().chain(&self.cycle)
    }

    /// The 1-based index of the state the closing step returns to
    pub fn loop_back(&self) -> usize {
        self.stem.len() + 1
    }
}

/// A counterexample warpspec printed
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Counterexample {
    Safety(SafetyTrace),
    Lasso(Lasso),
}

/// What a report holds for the validator
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Parsed {
    /// The counterexamples to validate: one, or each failure a `--continue` run traced
    Counterexamples(Vec<Counterexample>),
    /// An invariant violation or a deadlock, the failures TLC prints a trace for, that
    /// warpspec reported without one: the first such failure, and a description
    UntracedSafety(Witness, String),
    /// No counterexample: a pass, or a failure of another kind warpspec prints no trace for
    NoTrace(String),
}

fn field<'a>(v: &'a Value, key: &str) -> Option<&'a Value> {
    v.get(key).filter(|x| !x.is_null())
}

fn text<'a>(v: &'a Value, key: &str) -> Option<&'a str> {
    field(v, key).and_then(Value::as_str)
}

/// The action a step names: its `call`, the operator with its constant arguments
/// (`Send(p1,0)`), where it gives one, else its `action`, the bare operator TLC 1.7 prints.
/// A call must be a call of the operator its action names
fn step_action(step: &Value, at: usize) -> Result<Option<&str>, String> {
    let action = text(step, "action");
    // a null call is no omitted one, as a report that names no call leaves the key out
    let call = match step.get("call") {
        None => None,
        Some(Value::String(call)) => Some(call.as_str()),
        Some(other) => return Err(format!("state {at} names the call {other}, not a string")),
    };
    match call {
        None => Ok(action),
        Some(call) if action == call.split_once('(').map(|(op, _)| op) => Ok(Some(call)),
        Some(call) => Err(format!(
            "state {at} names the call {call} but the action {}",
            action.unwrap_or("none")
        )),
    }
}

fn parse_state(step: &Value, at: usize) -> Result<State, String> {
    // under an ALIAS, `tla` holds its fields and `unaliased` the state's variables
    let tla = field(step, "unaliased")
        .and_then(|u| field(u, "tla"))
        .or_else(|| field(step, "tla"))
        .and_then(Value::as_object)
        .ok_or_else(|| format!("state {at} has no `tla` map"))?;
    let mut vars = BTreeMap::new();
    for (name, value) in tla {
        let value = value
            .as_str()
            .ok_or_else(|| format!("state {at}: `{name}` is not TLA+ text"))?;
        vars.insert(name.clone(), value.to_string());
    }
    State::new(vars).ok_or_else(|| format!("state {at} has no variables"))
}

/// Parses `steps`, numbered from `first`, checking each `state` number and that only state 1
/// comes from the initial predicate
fn parse_steps(steps: &[Value], first: usize) -> Result<Vec<Step>, String> {
    let mut out = Vec::with_capacity(steps.len());
    for (k, step) in steps.iter().enumerate() {
        let at = first + k;
        if let Some(n) = field(step, "state")
            && n.as_u64() != Some(at as u64)
        {
            return Err(format!("state {at} is numbered {n}"));
        }
        let action = match step_action(step, at)? {
            Some("Initial predicate") if at == 1 => Action::Initial,
            Some("Initial predicate") => {
                return Err(format!("state {at} claims to be an initial state"));
            }
            Some(_) | None if at == 1 => {
                return Err("state 1 does not come from the initial predicate".into());
            }
            Some(name) => Action::Named(name.to_string()),
            None => return Err(format!("state {at} has no action")),
        };
        out.push(Step {
            action,
            state: parse_state(step, at)?,
        });
    }
    if let Some(head) = out.first() {
        let names: Vec<&String> = head.state.vars().keys().collect();
        for (k, step) in out.iter().enumerate() {
            if step.state.vars().keys().collect::<Vec<_>>() != names {
                return Err(format!(
                    "state {} has other variables than state 1",
                    first + k
                ));
            }
        }
    }
    Ok(out)
}

/// The safety trace in `trace`, `None` when it is null or missing
fn safety_trace(
    trace: Option<&Value>,
    witness: Witness,
    search: Search,
) -> Result<Option<SafetyTrace>, String> {
    let Some(trace) = trace else {
        return Ok(None);
    };
    let steps = trace
        .as_array()
        .ok_or_else(|| "`trace` is not a list".to_string())?;
    if steps.is_empty() {
        return Err("`trace` is empty".into());
    }
    Ok(Some(SafetyTrace {
        witness,
        search,
        steps: parse_steps(steps, 1)?,
    }))
}

fn parse_safety(report: &Value, witness: Witness) -> Result<Parsed, String> {
    let what = witness.to_string();
    let safety = witness.is_safety();
    let search = if field(report, "invariants_before_stop").is_some_and(Value::is_array) {
        Search::Continue
    } else {
        Search::FirstFailure
    };
    Ok(
        match safety_trace(field(report, "trace"), witness.clone(), search)? {
            Some(t) => Parsed::Counterexamples(vec![Counterexample::Safety(t)]),
            None if safety => Parsed::UntracedSafety(witness, format!("{what} without a trace")),
            None => Parsed::NoTrace(format!("{what} without a trace")),
        },
    )
}

/// The traces of a `--continue` report's `violations`, each a path to the first state that
/// fails that way; the top level repeats the first
fn parse_continued(list: &[Value]) -> Result<Parsed, String> {
    let mut out = Vec::new();
    let mut untraced = Vec::new();
    let mut untraced_safety = None;
    for (k, v) in list.iter().enumerate() {
        let name = text(v, "name");
        let witness = match (text(v, "kind"), name) {
            (Some("invariant"), Some(n)) => Witness::Invariant(n.to_string()),
            (Some("evaluation"), Some(n)) => Witness::InvariantError(n.to_string()),
            (Some("deadlock"), _) => Witness::Deadlock,
            (Some("encoding_overflow"), _) => {
                untraced.push("an encoding overflow".to_string());
                continue;
            }
            (kind, _) => {
                return Err(format!(
                    "`violations[{k}]` is a {} failure TLC has no counterpart for",
                    kind.unwrap_or("nameless")
                ));
            }
        };
        let what = witness.to_string();
        let first = (witness.is_safety() && untraced_safety.is_none()).then(|| witness.clone());
        match safety_trace(field(v, "trace"), witness, Search::Continue)
            .map_err(|e| format!("`violations[{k}]`: {e}"))?
        {
            Some(t) => out.push(Counterexample::Safety(t)),
            None => {
                untraced_safety = untraced_safety.or(first);
                untraced.push(format!("{what} without a trace"));
            }
        }
    }
    if !out.is_empty() && untraced_safety.is_some() {
        return Err(untraced.join(", "));
    }
    Ok(if out.is_empty() {
        if untraced.is_empty() {
            Parsed::NoTrace("a --continue run without failures".into())
        } else if let Some(w) = untraced_safety {
            Parsed::UntracedSafety(w, untraced.join(", "))
        } else {
            Parsed::NoTrace(untraced.join(", "))
        }
    } else {
        Parsed::Counterexamples(out)
    })
}

/// Reads the finite prefix of an action or safety-temporal violation
pub fn parse_prefix(report: &Value) -> Result<PropertyPrefix, String> {
    let violation = field(report, "violation").ok_or("the report claims no violation")?;
    let kind = match text(violation, "kind") {
        Some("action") => PrefixKind::Action,
        Some("safety_temporal") => PrefixKind::SafetyTemporal,
        _ => return Err("the report claims no action or safety-temporal violation".into()),
    };
    let property = text(violation, "property").ok_or("the violation names no property")?;
    let steps = field(report, "trace")
        .and_then(Value::as_array)
        .filter(|steps| !steps.is_empty())
        .ok_or("the violation has no trace")?;
    Ok(PropertyPrefix {
        kind,
        property: property.to_string(),
        steps: parse_steps(steps, 1)?,
    })
}

fn parse_lasso(report: &Value, property: &str) -> Result<Parsed, String> {
    let Some(lasso) = field(report, "lasso_trace") else {
        return Ok(Parsed::NoTrace(format!(
            "temporal property {property} without a lasso"
        )));
    };
    let list = |key: &str| {
        field(lasso, key)
            .and_then(Value::as_array)
            .ok_or_else(|| format!("`lasso_trace.{key}` is not a list"))
    };
    let stem = list("stem")?;
    let cycle = list("cycle")?;
    if cycle.is_empty() {
        return Err("the lasso's cycle is empty".into());
    }
    let all: Vec<Value> = stem.iter().chain(cycle).cloned().collect();
    let mut steps = parse_steps(&all, 1)?;
    let cycle_steps = steps.split_off(stem.len());
    let back = field(lasso, "back_to").ok_or_else(|| "the lasso has no `back_to`".to_string())?;
    let target = field(back, "state").and_then(Value::as_u64);
    let closing = match step_action(back, target.map_or(0, |t| t as usize))? {
        Some("Stuttering") => {
            if cycle_steps.len() != 1 {
                return Err(format!(
                    "a stuttering lasso's cycle has {} states, not 1",
                    cycle_steps.len()
                ));
            }
            Closing::Stutter
        }
        // a one-state cycle closes on its own state, which every `[A]_v` allows as a stutter,
        // so a name on it could never be checked; warpspec prints such a cycle as stuttering
        Some(name) if cycle_steps.len() == 1 => {
            return Err(format!(
                "a one-state cycle closes with {name}, not a stuttering step"
            ));
        }
        Some(name) => Closing::Named(name.to_string()),
        None => return Err("`back_to` names no action".into()),
    };
    let out = Lasso {
        property: property.to_string(),
        stem: steps,
        cycle: cycle_steps,
        closing,
    };
    if target != Some(out.loop_back() as u64) {
        return Err(format!(
            "`back_to` returns to state {}, not the cycle's first state {}",
            target.map_or_else(|| "?".to_string(), |t| t.to_string()),
            out.loop_back()
        ));
    }
    Ok(Parsed::Counterexamples(vec![Counterexample::Lasso(out)]))
}

/// Reads the counterexample from a `warpspec check --json` report; an `Err` names what is
/// malformed about it
pub fn parse_report(report: &Value) -> Result<Parsed, String> {
    let Some(list) = field(report, "violations") else {
        return parse_primary(report);
    };
    let list = list
        .as_array()
        .ok_or_else(|| "`violations` is not a list".to_string())?;
    // a --continue search that finds nothing lists nothing and passes, so the top level
    // alone says what the run found, and a trace there is a first failure's
    let Some(first) = list.first() else {
        return parse_primary(report);
    };
    // warpspec copies the list's first failure, the one that sets the exit code, to the top
    // level, so a top level that says anything else is not a report it writes
    let listed = (text(first, "kind"), text(first, "name"));
    let Some(top) = top_failure(report) else {
        return Err(format!(
            "the report's result `{}` is not the failure `violations[0]` lists",
            text(report, "result").unwrap_or("?")
        ));
    };
    if (Some(top.0), top.1) != listed {
        return Err(format!(
            "the top level reports {} but `violations[0]` lists {}",
            failure_text(Some(top.0), top.1),
            failure_text(listed.0, listed.1)
        ));
    }
    if field(report, "trace") != field(first, "trace") {
        return Err("the top-level `trace` is not the trace of `violations[0]`".into());
    }
    parse_continued(list)
}

/// The failure a report's top level names, as a `--continue` list gives its `kind` and
/// `name`; `None` for a verdict no list entry has
fn top_failure(report: &Value) -> Option<(&str, Option<&str>)> {
    match text(report, "result")? {
        "violation" => {
            let violation = field(report, "violation")?;
            match text(violation, "kind") {
                None | Some("invariant") => Some(("invariant", text(violation, "property"))),
                Some(_) => None,
            }
        }
        "deadlock" => Some(("deadlock", None)),
        "error" => {
            let error = field(report, "error")?;
            match text(error, "kind")? {
                kind @ "evaluation" => Some((kind, text(error, "invariant"))),
                _ => None,
            }
        }
        // warpspec's encoding limit, which a `--continue` list names as its own failure
        "stopped" => {
            let error = field(report, "error")?;
            match text(error, "kind")? {
                kind @ "encoding_overflow" => Some((kind, text(error, "invariant"))),
                _ => None,
            }
        }
        _ => None,
    }
}

fn failure_text(kind: Option<&str>, name: Option<&str>) -> String {
    match name {
        Some(name) => format!("{} {name}", kind.unwrap_or("a nameless failure")),
        None => kind.unwrap_or("a nameless failure").to_string(),
    }
}

/// The counterexample a report's `result`, `violation`, `error`, `trace` and `lasso_trace`
/// describe
fn parse_primary(report: &Value) -> Result<Parsed, String> {
    let result = text(report, "result").ok_or_else(|| "the report has no `result`".to_string())?;
    match result {
        "violation" => {
            let violation = field(report, "violation").ok_or("a violation with no `violation`")?;
            let property = text(violation, "property")
                .or_else(|| text(violation, "name"))
                .ok_or_else(|| "the violation names no property".to_string())?;
            match text(violation, "kind") {
                None | Some("invariant") => {
                    parse_safety(report, Witness::Invariant(property.to_string()))
                }
                Some("temporal") => parse_lasso(report, property),
                Some(kind) => Ok(Parsed::NoTrace(format!(
                    "{kind} property {property}: warpspec prints no trace for it"
                ))),
            }
        }
        "deadlock" => parse_safety(report, Witness::Deadlock),
        "error" => {
            let error = field(report, "error");
            let kind = error.and_then(|e| text(e, "kind")).unwrap_or("unknown");
            match (kind, error.and_then(|e| text(e, "invariant"))) {
                ("evaluation", Some(name)) if field(report, "trace").is_some() => {
                    parse_safety(report, Witness::InvariantError(name.to_string()))
                }

                (kind, invariant) => Ok(Parsed::NoTrace(format!(
                    "{kind} error{} without a trace",
                    invariant.map(|i| format!(" in {i}")).unwrap_or_default()
                ))),
            }
        }
        // warpspec's encoding limit, whose trace leads to the value it could not hold
        "stopped"
            if field(report, "error").and_then(|e| text(e, "kind"))
                == Some("encoding_overflow")
                && field(report, "trace").is_some() =>
        {
            let error = field(report, "error");
            let witness = Witness::Overflow {
                invariant: error.and_then(|e| text(e, "invariant")).map(str::to_string),
                action: error.and_then(|e| text(e, "action")).map(str::to_string),
            };
            parse_safety(report, witness)
        }
        "ok" => match ["violation", "error", "trace", "lasso_trace"]
            .into_iter()
            .find(|key| field(report, key).is_some())
        {
            Some(key) => Err(format!("a report that passes carries a `{key}`")),
            None => Ok(Parsed::NoTrace("result ok".into())),
        },
        other => Ok(Parsed::NoTrace(format!("result {other}"))),
    }
}

#[cfg(test)]
mod tests {
    use serde_json::json;

    use super::*;

    /// A deadlock report whose second state the step `second` leads to
    fn deadlock(second: Value) -> Value {
        let mut second = second;
        second["state"] = json!(2);
        second["tla"] = json!({"x": "1"});
        json!({
            "result": "deadlock",
            "trace": [
                {"state": 1, "action": "Initial predicate", "tla": {"x": "0"}},
                second,
            ],
        })
    }

    fn actions(parsed: Parsed) -> Vec<Action> {
        let Parsed::Counterexamples(list) = parsed else {
            panic!("no counterexample: {parsed:?}");
        };
        let [Counterexample::Safety(trace)] = list.as_slice() else {
            panic!("not one safety trace: {list:?}");
        };
        trace.steps.iter().map(|s| s.action.clone()).collect()
    }

    #[test]
    fn a_step_names_its_call_over_its_bare_action() {
        let call = parse_report(&deadlock(json!({"action": "Send", "call": "Send(p1,0)"})));
        assert_eq!(
            actions(call.unwrap()),
            [Action::Initial, Action::Named("Send(p1,0)".into())]
        );
        let bare = parse_report(&deadlock(json!({"action": "Send"})));
        assert_eq!(
            actions(bare.unwrap()),
            [Action::Initial, Action::Named("Send".into())]
        );
    }

    #[test]
    fn a_call_of_another_operator_is_malformed() {
        let relabeled = parse_report(&deadlock(json!({"action": "Bump", "call": "Send(p1,0)"})));
        assert_eq!(
            relabeled.unwrap_err(),
            "state 2 names the call Send(p1,0) but the action Bump"
        );
        let unnamed = parse_report(&deadlock(json!({"call": "Send(p1,0)"})));
        assert_eq!(
            unnamed.unwrap_err(),
            "state 2 names the call Send(p1,0) but the action none"
        );
        let numbered = parse_report(&deadlock(json!({"action": "Send", "call": 123})));
        assert_eq!(
            numbered.unwrap_err(),
            "state 2 names the call 123, not a string"
        );
        let null = parse_report(&deadlock(json!({"action": "Send", "call": null})));
        assert_eq!(
            null.unwrap_err(),
            "state 2 names the call null, not a string"
        );
    }

    #[test]
    fn an_aliased_step_is_read_as_its_state() {
        let step = serde_json::json!({
            "tla": {"total": "1"},
            "unaliased": {"tla": {"x": "1", "y": "0"}},
        });
        let s = parse_state(&step, 1).unwrap();
        assert_eq!(s.vars().keys().collect::<Vec<_>>(), ["x", "y"]);
        let plain = serde_json::json!({"tla": {"x": "2"}});
        assert_eq!(parse_state(&plain, 1).unwrap().vars()["x"], "2");
    }
}
