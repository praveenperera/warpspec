//! A found path as TLC's counterexample text and the runner's trace JSON

use super::*;
use color_eyre::eyre::{Result, bail, eyre};
use serde_json::{Map, Value, json};
use crate::generated::{Fault, InvFailure, OverflowAction, Spec, Stage};
use super::overflow::overflow_and_successor;

/// Whether the verified behavior has a printable representation
#[derive(Debug)]
pub enum RenderOutcome<T = Rendered> {
    /// The complete trace
    Rendered(T),
    /// A pruned value has no printable representation
    Unprintable(Unprintable),
}

/// A variable of the successor a trace ends at that warpspec cannot print, which
/// leaves no trace to show
#[derive(Debug)]
pub struct Unprintable {
    /// The variable's name
    pub var: &'static str,
}

impl std::fmt::Display for Unprintable {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "the successor's {} cannot be printed", self.var)
    }
}

/// The TLA+ variable values of the first pruned successor of `parent` failing with `code` at
/// 1-based TLC `level` (Init is 1, its successors are 2, ...), for `--explain-error` when no
/// trace is rendered; a value the model cannot print is null
pub(crate) fn pruned_state_tla<P: Spec>(parent: &P::St, code: u32, level: u64) -> Option<Value> {
    let regs = crate::rt::snapshot();
    let writes = crate::generated::writes_registers::<P>();
    let was = crate::rt::mute(if writes { crate::rt::Mute::Prints } else { crate::rt::Mute::All });
    crate::rt::set_thread_level(None);
    crate::rt::set_level(level.saturating_sub(1));
    crate::rt::expand_begin();
    let found = first_pruned::<P, _>(parent, code, |slot, it| (slot, it.to_vec()));
    // a variable the model cannot print, such as a set TLC cannot enumerate, is null, so the
    // error is still classified where the invariant never reads it
    let res = found.map(|(slot, it)| {
        let shown = Shown::Pruned { from: parent, slot, it: &it };
        let tla: Map<String, Value> = P::meta()
            .var_names
            .iter()
            .enumerate()
            .map(|(i, name)| {
                let mut text = String::new();
                let v = shown.fmt::<P>(i, &mut text).map_or(Value::Null, |()| Value::String(text));
                (name.to_string(), v)
            })
            .collect();
        json!({ "tla": tla, "level": level })
    });
    crate::rt::mute(was);
    crate::rt::restore(&regs);
    res
}

/// The TLA+ variable values of kept state `s` at 1-based TLC `level`, for `--explain-error`
/// to classify an error raised on it; a value the model cannot print is null
pub(crate) fn kept_state_tla<P: Spec>(s: &P::St, level: u64) -> Option<Value> {
    let shown: Shown<'_, P::St> = Shown::Kept(s);
    let tla: Map<String, Value> = P::meta()
        .var_names
        .iter()
        .enumerate()
        .map(|(i, name)| {
            let mut text = String::new();
            let v = shown.fmt::<P>(i, &mut text).map_or(Value::Null, |()| Value::String(text));
            (name.to_string(), v)
        })
        .collect();
    Some(json!({ "tla": tla, "level": level }))
}


/// The values of every variable of kept state `s`, by name, as JSON and as TLA+ text
pub(crate) fn vars_json<P: Spec>(s: &P::St) -> Result<(Value, Value)> {
    Shown::Kept(s).vars_json::<P>()
}

/// A state of a trace: one the search keeps, or the pruned state it ends in
enum Shown<'a, St> {
    Kept(&'a St),
    Pruned {
        from: &'a St,
        slot: u32,
        it: &'a [u64],
    },
    Init(usize),
    /// A displayable successor outside the state encoding, one value per variable
    Decoded(Vec<Val>),
}

impl<St> Shown<'_, St> {
    fn decode<P: Spec<St = St>>(&self, i: usize) -> Result<Val> {
        match *self {
            Shown::Decoded(ref vals) => vals.get(i).cloned().ok_or_else(|| eyre!("the successor has no variable {i}")),
            Shown::Kept(s) => P::decode_var(s, i),
            // the generator leaves a value it cannot print undecoded, so its decoder visits nothing
            Shown::Pruned { from, slot, it } => P::decode_pruned_var(from, slot, it, i),
            Shown::Init(j) => P::decode_init_pruned_var(j, i),
        }
    }

    fn fmt<P: Spec<St = St>>(&self, i: usize, out: &mut String) -> Result<()> {
        match *self {
            Shown::Kept(s) => P::fmt_var(s, i, out),
            Shown::Pruned { from, slot, it } => {
                // its text would be empty rather than fail
                self.decode::<P>(i)?;
                P::fmt_pruned_var(from, slot, it, i, out)
            }
            Shown::Init(j) => P::fmt_init_pruned_var(j, i, out),
            Shown::Decoded(_) => {
                self.decode::<P>(i)?.write_tla(out);
                Ok(())
            }
        }
    }

    /// The state as TLC prints it, one `/\ name = value` line per variable, or just
    /// `name = value` for a lone variable
    fn text<P: Spec<St = St>>(&self) -> Result<String> {
        let n = P::meta().var_names.len();
        let mut out = String::new();
        for (i, name) in P::meta().var_names.iter().enumerate() {
            if i > 0 {
                out.push('\n');
            }
            if n > 1 {
                out.push_str("/\\ ");
            }
            out.push_str(name);
            out.push_str(" = ");
            self.fmt::<P>(i, &mut out)?;
        }

        Ok(out)
    }

    /// The values of every variable, by name
    fn vars_json<P: Spec<St = St>>(&self) -> Result<(Value, Value)> {
        let (mut vars, mut tla) = (Map::new(), Map::new());
        for (i, name) in P::meta().var_names.iter().enumerate() {
            vars.insert(name.to_string(), self.decode::<P>(i)?.to_json());
            let mut text = String::new();
            self.fmt::<P>(i, &mut text)?;
            tla.insert(name.to_string(), Value::String(text));
        }

        Ok((Value::Object(vars), Value::Object(tla)))
    }
}

/// A trace ready to print: TLC's text and the JSON the run prints
#[derive(Debug)]
pub struct Rendered {
    pub text: String,
    pub json: Value,
}

/// The action into a trace state, as TLC names it: none for an initial state, else its slot's
/// name, the call with its constant arguments (`Send(p1,0)`) where TLC splits Next into one
fn action<P: Spec>(slot: Option<u32>) -> &'static str {
    match slot {
        None => "Initial predicate",
        Some(k) => P::meta().slot_names.get(k as usize).copied().unwrap_or("Next"),
    }
}

/// A state a trace shows, with the slot into it
type ShownStep<'a, St> = (Shown<'a, St>, Option<u32>);

/// Each state `path` shows with the slot into it, the pruned one it ends in included
fn shown_of<P: Spec>(path: &Path<P::St>) -> Result<RenderOutcome<Vec<ShownStep<'_, P::St>>>> {
    let mut shown: Vec<ShownStep<P::St>> = path
        .states
        .iter()
        .enumerate()
        .map(|(i, s)| (Shown::Kept(s), i.checked_sub(1).map(|j| path.slots[j])))
        .collect();
    match &path.pruned {
        Some(PrunedEnd::Successor { slot, it, .. }) => {
            let from = path
                .states
                .last()
                .ok_or_else(|| eyre!("a pruned successor with no state before it"))?;
            let mut values = Vec::new();
            for (i, &var) in P::meta().var_names.iter().enumerate() {
                let Ok(value) = P::decode_pruned_var(from, *slot, it, i) else {
                    return Ok(RenderOutcome::Unprintable(Unprintable { var }));
                };
                values.push(value);
            }
            shown.push((Shown::Decoded(values), Some(*slot)));
        }
        Some(PrunedEnd::Init(j)) => shown.push((Shown::Init(*j), None)),
        None => {}
    }
    Ok(RenderOutcome::Rendered(shown))
}

/// `path` as TLC prints a counterexample, and as JSON; `inv` is the failure the run reported
/// for an invariant target. An overflow's trace names the action that overflowed from its
/// last state, and appends the generated successor when a CONSTRAINT or ACTION_CONSTRAINT
/// check failed on it (matching TLC's BFS and DFID traces)
pub fn render<P: Spec>(path: &Path<P::St>, inv: Option<InvFailure>, checks: PrunedChecks) -> Result<RenderOutcome> {
    render_with::<P>(path, inv, checks, true)
}

/// As [`render`], for `--simulate`: TLC's simulator does not append a successor whose
/// CONSTRAINT or ACTION_CONSTRAINT check failed, ending its trace at the source state
pub fn render_simulation<P: Spec>(path: &Path<P::St>, inv: Option<InvFailure>, checks: PrunedChecks) -> Result<RenderOutcome> {
    render_with::<P>(path, inv, checks, false)
}

fn render_with<P: Spec>(path: &Path<P::St>, inv: Option<InvFailure>, checks: PrunedChecks, include_pruning_successor: bool) -> Result<RenderOutcome> {
    crate::progress::pause();
    // an overflow's site, raised class, and check stage, when the model names them
    let mut site = None;
    let mut stage = None;
    let mut raised_class: Option<crate::generated::Raised> = None;
    // the successor TLC's trace ends at when a CONSTRAINT or ACTION_CONSTRAINT check on it
    // raised the error, with the slot that built it
    let mut raised: Option<(Vec<Val>, u32)> = None;
    use warpspec_abi::wire::{ViolationDetail, ViolationKind};
    let (kind, name, head) = match (path.target, inv) {
        (Target::Deadlock, _) => (ViolationKind::Deadlock, None, "Error: Deadlock reached.".to_string()),
        (Target::Overflow, _) => {
            let last = path.states.last().ok_or_else(|| eyre!("an empty trace"))?;
            let n = path.states.len();
            let (action, vals) = path.expansion.again(|| overflow_and_successor::<P>(last, n, checks, include_pruning_successor));
            match action.ok_or_else(|| eyre!("no action overflows from the trace's last state"))? {
                OverflowAction::Slot { slot, fault, site: s, stage: st } => {
                    site = s;
                    raised_class = crate::generated::Raised::of(Some(fault));
                    let a = op_name(slot_name::<P>(slot));
                    if let Some(vals) = vals {
                        match vals? {
                            RenderOutcome::Rendered(values) => raised = Some((values, slot)),
                            RenderOutcome::Unprintable(e) => return Ok(RenderOutcome::Unprintable(e)),
                        }
                    }
                    if raised_class.is_some() || st.on_successor() {
                        stage = Some(st);
                    }
                    let head = match (fault, st) {
                        (Fault::Overflow, _) => format!("Error: Encoding overflow computing a successor of state {n} with action {a}"),
                        (Fault::Trap(reason), _) => format!("Error: Compiled stop ({reason}) computing a successor of state {n} with action {a}"),
                        // TLC's words, without the message, which the model does not keep
                        (Fault::Assert, Stage::Next) => format!("Error: The first argument of Assert evaluated to FALSE computing a successor of state {n} with action {a}"),
                        (Fault::Eval | Fault::Module | Fault::Undefined | Fault::Unknown, Stage::Next) => format!("Error: Evaluating action {a} failed computing a successor of state {n}"),
                        (Fault::Assert, Stage::Constraint) => format!("Error: The first argument of Assert evaluated to FALSE evaluating the CONSTRAINT on the successor of state {n} that action {a} built"),
                        (Fault::Eval | Fault::Module | Fault::Undefined | Fault::Unknown, Stage::Constraint) => format!("Error: Evaluating the CONSTRAINT failed on the successor of state {n} that action {a} built"),
                        (Fault::Assert, Stage::ActionConstraint) => format!("Error: The first argument of Assert evaluated to FALSE evaluating the ACTION_CONSTRAINT on the successor of state {n} that action {a} built"),
                        (Fault::Assert, Stage::Fingerprint) => format!("Error: The first argument of Assert evaluated to FALSE fingerprinting the successor of state {n} that action {a} built"),
                        (Fault::Eval | Fault::Module | Fault::Undefined | Fault::Unknown, Stage::Fingerprint) => format!("Error: Fingerprinting the successor of state {n} that action {a} built failed"),
                        (Fault::Eval | Fault::Module | Fault::Undefined | Fault::Unknown, Stage::ActionConstraint) => format!("Error: Evaluating the ACTION_CONSTRAINT failed on the successor of state {n} that action {a} built"),
                    };
                    (fault.kind(), Some(a), head)
                }
                OverflowAction::Unnamed => (ViolationKind::Encoding, None, format!("Error: Encoding overflow computing a successor of state {n}")),
            }
        }
        (Target::Invariant(_) | Target::KeptInvariant(_) | Target::PrunedInvariant(_), Some(InvFailure::Violated(n))) => (ViolationKind::Invariant, Some(n), format!("Error: Invariant {n} is violated")),
        (Target::Invariant(_) | Target::KeptInvariant(_) | Target::PrunedInvariant(_), Some(InvFailure::EvalError(n))) => (ViolationKind::InvariantEvaluation, Some(n), format!("Error: Evaluating invariant {n} failed")),
        (Target::Invariant(_) | Target::KeptInvariant(_) | Target::PrunedInvariant(_), Some(InvFailure::Overflow(n))) => (ViolationKind::InvariantOverflow, Some(n), format!("Error: Encoding overflow evaluating invariant {n}")),
        (Target::Invariant(c) | Target::KeptInvariant(c) | Target::PrunedInvariant(c), None) => bail!("invariant code {c:#x} with no failure to name"),
        (Target::Property(PropertyKind::Initial, n), _) => (ViolationKind::Initial, Some(n), format!("Error: Property {n} is violated")),
        (Target::Property(PropertyKind::Action, n), _) => (ViolationKind::Action, Some(n), format!("Error: Action property {n} is violated")),
        (Target::Atom(n), _) => (ViolationKind::AtomError, Some(n), format!("Error: Evaluating the liveness check {n} failed")),
    };
    // TLC words a false invariant or initial-state property on an initial state apart
    let lone_initial = matches!(inv, Some(InvFailure::Violated(_))) || matches!(path.target, Target::Property(PropertyKind::Initial, _));
    let mut shown = match shown_of::<P>(path)? {
        RenderOutcome::Rendered(s) => s,
        RenderOutcome::Unprintable(e) => return Ok(RenderOutcome::Unprintable(e)),
    };
    if let Some((vals, slot)) = raised {
        shown.push((Shown::Decoded(vals), Some(slot)));
    }
    let n = shown.len();
    // TLC reports an initial state's error evaluating an invariant as one computing the
    // initial states
    let head = if matches!(inv, Some(InvFailure::EvalError(_))) && n == 1 { head + crate::generated::INIT_SUFFIX } else { head };
    let mut text = head;
    let mut steps = Vec::new();
    for (i, (s, slot)) in shown.iter().enumerate() {
        let state = s.text::<P>()?;
        if lone_initial && n == 1 {
            text.push_str(" by the initial state:\n");
        } else {
            if i == 0 {
                text.push_str(if matches!(path.target, Target::Deadlock) { "\n" } else { ".\n" });
                text.push_str("Error: The behavior up to this point is:\n");
            }

            text.push_str(&format!("State {}: <{}>\n", i + 1, op_name(action::<P>(*slot))));
        }

        text.push_str(&state);
        text.push_str("\n\n");
        steps.push(step_json::<P>(s, i + 1, action::<P>(*slot), *slot)?);
    }

    let violation = ViolationDetail {
        kind, name: name.map(str::to_owned), site,
        raised: raised_class.map(crate::generated::Raised::kind),
        stage,
    };
    Ok(RenderOutcome::Rendered(Rendered { text, json: serde_json::to_value(warpspec_abi::wire::FailureTrace { violation, trace: steps })? }))
}

/// A liveness counterexample: a behavior that runs from an initial state through `stem` into
/// `cycle` and then repeats `cycle` forever. Neither part holds a stuttering step, so a cycle of
/// one state that no action of Next maps to itself is the behavior stuttering there
#[derive(Debug)]
pub struct Lasso<St> {
    /// The states before the cycle, starting with an initial state when not empty
    pub stem: Vec<St>,
    /// The states of the cycle, never empty: the last steps back to the first
    pub cycle: Vec<St>,
}

impl<St: AsRef<[u64]>> Lasso<St> {
    /// The lasso through the states of a behavior's path: `stem` leads into `cycle`, whose last
    /// state steps back to its first. Stuttering steps (a state repeated) are dropped, as a TLA+
    /// property cannot tell a behavior from one with stuttering steps added or removed
    pub fn new(stem: Vec<St>, cycle: Vec<St>) -> Result<Self> {
        let same = |a: &St, b: &St| a.as_ref() == b.as_ref();
        let mut cycle = cycle;
        cycle.dedup_by(|b, a| same(a, b));
        while cycle.len() > 1 && same(&cycle[0], &cycle[cycle.len() - 1]) {
            cycle.pop();
        }

        let Some(first) = cycle.first() else { bail!("a lasso needs a cycle") };
        let mut stem = stem;
        stem.dedup_by(|b, a| same(a, b));
        if stem.last().is_some_and(|s| same(s, first)) {
            stem.pop();
        }

        Ok(Self { stem, cycle })
    }

    /// Steps from an initial state to the first state of the cycle
    pub fn stem_steps(&self) -> u64 {
        self.stem.len() as u64
    }

    /// Steps once around the cycle, 1 for a state that stutters forever
    pub fn cycle_steps(&self) -> u64 {
        self.cycle.len() as u64
    }
}

/// One decoded state of a counterexample as JSON, `number` counting from 1 as TLC does
fn step_json<P: Spec>(
    s: &Shown<P::St>,
    number: usize,
    action: &str,
    slot: Option<u32>,
) -> Result<Value> {
    let (vars, tla) = s.vars_json::<P>()?;
    let mut step = json!({"state": number, "vars": vars, "tla": tla});
    named(&mut step, action);
    if let Some(k) = slot {
        step["slot"] = json!(k);
    }
    if !matches!(s, Shown::Kept(_)) {
        // the search never keeps this state, so no further step leaves it
        step["pruned"] = json!(true);
    }

    Ok(step)
}

/// Names a step by its action's operator, as TLC 1.7 prints it, and by its `call` too where
/// the action is one with constant arguments
fn named(step: &mut Value, action: &str) {
    step["action"] = json!(op_name(action));
    if action.contains('(') {
        step["call"] = json!(action);
    }
}

/// The operator an action names: `Send` for the call `Send(p1,0)`
pub(crate) fn op_name(action: &str) -> &str {
    action.split_once('(').map_or(action, |(op, _)| op)
}

/// Slot `k`'s action (see `action`)
fn slot_name<P: Spec>(k: u32) -> &'static str {
    P::meta().slot_names.get(k as usize).copied().unwrap_or("Next")
}

/// `lasso`, a counterexample to the temporal property `property`, as TLC prints it and as
/// JSON: `{"stem": [state], "cycle": [state], "back_to": {"state", "action", "slot"}}` where
/// each state is shaped like a safety trace's and `back_to` is the step that closes the cycle,
/// with `"action": "Stuttering"` and no slot when the last state stutters forever
///
/// Under VIEW the lasso is replayed strictly as TLC replays it, from each state shown to the
/// first successor in the next node's view; it fails when that concrete state has no step to
/// the next view or the closing step misses the concrete cycle start
pub fn render_lasso<P: Spec>(property: &str, lasso: &Lasso<P::St>) -> Result<Rendered> {
    crate::progress::pause();
    let mut text = format!("Error: Temporal property {property} was violated.\n\nError: The following behavior constitutes a counter-example:\n\n");
    let all: Vec<&P::St> = lasso.stem.iter().chain(&lasso.cycle).collect();
    let (mut stem, mut cycle) = (Vec::new(), Vec::new());
    // the states shown, each the step's from the one before
    let mut shown_states: Vec<P::St> = Vec::new();
    for (i, s) in all.iter().enumerate() {
        let (slot, s) = match i {
            0 => (None, **s),
            _ => {
                let (k, t) = lasso_step::<P>(&shown_states[i - 1], s).ok_or_else(|| eyre!("no slot builds lasso state {} from state {i}", i + 1))?;
                (Some(k), t)
            }
        };
        if s.as_ref() != all[i].as_ref() {
            bail!("replay differs from the verified concrete witness");
        }
        shown_states.push(s);
        let action = slot.map_or("Initial predicate", slot_name::<P>);
        text.push_str(&format!("State {}: <{}>\n", i + 1, op_name(action)));
        let shown = Shown::Kept(&s);
        text.push_str(&shown.text::<P>()?);
        text.push_str("\n\n");
        let step = step_json::<P>(&shown, i + 1, action, slot)?;
        if i < lasso.stem.len() {
            stem.push(step)
        } else {
            cycle.push(step)
        }
    }

    let (first, last) = (lasso.stem.len() + 1, all.len());
    // a one-state cycle repeats that state, which TLC prints as stuttering even when an
    // action of Next leaves it unchanged
    let start = shown_states[first - 1].as_ref();
    let back_to = match lasso.cycle.len() {
        1 => {
            if start != lasso.cycle[0].as_ref() {
                bail!("replay reaches a different state for stuttering");
            }
            text.push_str(&format!("State {}: Stuttering\n", last + 1));
            json!({"state": last, "action": "Stuttering"})
        }
        _ => {
            let (k, target) = lasso_step::<P>(&shown_states[last - 1], &lasso.cycle[0])
                .ok_or_else(|| eyre!("no slot builds lasso state {first} from state {last}"))?;
            if target.as_ref() != start {
                bail!("the closing step reaches a different concrete state");
            }
            text.push_str(&format!("Back to state {first}: <{}>\n\n", op_name(slot_name::<P>(k))));
            let mut back = json!({"state": first, "slot": k});
            named(&mut back, slot_name::<P>(k));
            back
        }
    };

    Ok(Rendered { text, json: json!({"stem": stem, "cycle": cycle, "back_to": back_to}) })
}

/// `states`, a finite behavior from an initial state that violates safety-temporal PROPERTY
/// `property` (`LiveCheck.TableauLiveChecker.printErrorTrace`, exit 12), as TLC prints it and
/// as a safety trace's JSON
pub fn render_safety_temporal<P: Spec>(property: &str, states: &[P::St]) -> Result<Rendered> {
    crate::progress::pause();
    let mut text = format!("Error: Temporal property {property} was violated.\n\nError: The following behavior constitutes a counter-example:\n\n");
    let mut steps = Vec::with_capacity(states.len());
    let mut shown_states: Vec<P::St> = Vec::with_capacity(states.len());
    for (i, s) in states.iter().enumerate() {
        let (slot, s) = match i {
            0 => (None, *s),
            _ => {
                let (k, t) = lasso_step::<P>(&shown_states[i - 1], s).ok_or_else(|| eyre!("no slot builds safety-temporal state {} from state {i}", i + 1))?;
                (Some(k), t)
            }
        };
        shown_states.push(s);
        let action = slot.map_or("Initial predicate", slot_name::<P>);
        text.push_str(&format!("State {}: <{}>\n", i + 1, op_name(action)));
        let shown = Shown::Kept(&s);
        text.push_str(&shown.text::<P>()?);
        text.push_str("\n\n");
        steps.push(step_json::<P>(&shown, i + 1, action, slot)?);
    }
    Ok(Rendered { text, json: Value::Array(steps) })
}

/// `path`, a behavior from an initial state whose last step violates the `[][A]_v` PROPERTY
/// `property`, as TLC prints it, and its states as a safety trace's JSON
pub fn render_action<P: Spec>(property: &str, path: &Path<P::St>) -> Result<RenderOutcome> {
    render_step_failure::<P>(&format!("Error: Action property {property} is violated."), path)
}

/// `path` as TLC prints the behavior up to a step that failed an action property, the
/// trace's message `head` first; a step to a successor CONSTRAINT prunes ends in that state
pub fn render_step_failure<P: Spec>(head: &str, path: &Path<P::St>) -> Result<RenderOutcome> {
    crate::progress::pause();
    let mut text = format!("{head}\nError: The behavior up to this point is:\n");
    let mut steps = Vec::new();
    let shown = match shown_of::<P>(path)? {
        RenderOutcome::Rendered(s) => s,
        RenderOutcome::Unprintable(e) => return Ok(RenderOutcome::Unprintable(e)),
    };
    for (i, (s, slot)) in shown.iter().enumerate() {
        let action = action::<P>(*slot);
        text.push_str(&format!("State {}: <{action}>\n", i + 1));
        text.push_str(&s.text::<P>()?);
        text.push_str("\n\n");
        steps.push(step_json::<P>(s, i + 1, action, *slot)?);
    }

    Ok(RenderOutcome::Rendered(Rendered { text, json: Value::Array(steps) }))
}

/// An initial state a check fails on
pub enum Initial<'a, St> {
    /// One the search keeps
    Kept(&'a St),
    /// The one at this index of `SpecMeta::init_pruned`, which the CONSTRAINT prunes
    Pruned(usize),
}

impl<St> Initial<'static, St> {
    /// The initial state `item` names in Init's order
    pub fn of<P: Spec<St = St>>(item: crate::init_order::Item) -> Self {
        match item {
            crate::init_order::Item::Kept(i) => Self::Kept(&P::init()[i]),
            crate::init_order::Item::Pruned(j) => Self::Pruned(j),
        }
    }
}

/// The initial state `state` (kept or pruned) that falsifies the state-predicate conjunct of
/// PROPERTY `property`, as TLC prints it inside its message, and its one-state trace
pub fn render_initial_property<P: Spec>(property: &str, state: Initial<'_, P::St>) -> Result<Rendered> {
    render_initial::<P>(&format!("Property {property}"), state)
}

/// The one-state counterexample of an initial state, kept or pruned, that fails the invariant
/// `name`, as TLC prints it where it reports that failure beside another error
pub fn render_initial_invariant<P: Spec>(name: &str, item: crate::init_order::Item) -> Result<Rendered> {
    render_initial::<P>(&format!("Invariant {name}"), Initial::of::<P>(item))
}

/// The one-state counterexample of an initial state, kept or pruned, that `what` (`Property P`
/// or `Invariant I`) says it violates
fn render_initial<P: Spec>(what: &str, state: Initial<'_, P::St>) -> Result<Rendered> {
    crate::progress::pause();
    let shown = match state {
        Initial::Kept(s) => Shown::Kept(s),
        Initial::Pruned(j) => Shown::Init(j),
    };
    let text = format!(
        "Error: {what} is violated by the initial state:\n{}\n\n",
        shown.text::<P>()?
    );
    let step = step_json::<P>(&shown, 1, "Initial predicate", None)?;
    Ok(Rendered {
        text,
        json: Value::Array(vec![step]),
    })
}
