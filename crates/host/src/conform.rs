//! Trace conformance (`gen-cpu-conform`, `warpspec conform`): whether a log of a real system's
//! states, full or partial, is a behavior of the spec
//!
//! The first observation is matched against Init's states (those the CONSTRAINT keeps), and
//! each later one against the states the previous observation's matches reach in one step of
//! Next, after up to `--hidden` unobserved steps, or in none (a stuttering step) unless
//! `--no-stutter`. A variable the observation leaves out matches any value, and an action it
//! names keeps only the steps that action takes. The matches, deduplicated by their words, are
//! the frontier the next observation starts from; each keeps a clean (non-violating) path and,
//! when one exists, a violating witness path, each with the fewest hidden steps
//!
//! Along the way the invariants are checked on matched states and on the hidden states that
//! lead to a match (with `--hidden > 0` the walk comes first, so a hidden state that leads to
//! no match is never checked and its errors cannot stop the run), initial-state
//! PROPERTIES on the first observation's matches, and `[][A]_v` PROPERTIES on steps of Next.
//! Under partial observations or hidden steps, a violation is reported only when every spec
//! behavior consistent with the log up to that observation fails a check; if at least one
//! consistent behavior satisfies all checks while another fails, exploration continues along
//! both and a conforming run reports an undecidable-check note when the log ends. Temporal
//! PROPERTIES go unchecked, as no finite log violates them, though an evaluation error in one
//! stops matching
//!
//! A model that calls TLC's runtime operators runs as the search runs it: the ASSUMEs' and
//! Init's register writes happen first (with their prints muted), and `TLCGet("level")` is the
//! length of the behavior to each state, Init's states at 1, counting hidden steps but not
//! stuttering ones. States at different levels are told apart, as a level-dependent
//! CONSTRAINT may give them different successors
//!
//! A log no behavior explains stops at its first observation that no state matches, reporting
//! the states matched before it and the candidates nearest to it: Init's states for the first
//! observation, else the states the frontier reaches, ranked by how many observed variables
//! (and the action) they get wrong

pub mod observe;

use std::collections::{HashMap, HashSet};
use std::collections::hash_map::Entry;
use std::path::PathBuf;
use std::time::Instant;

use color_eyre::eyre::{Result, WrapErr, bail};
use serde_json::{Value, json};
use warpspec_abi::check_order::PrunedCheck;
use warpspec_abi::{FaultCause, FaultKind, FaultStage, MULT_MAX, decode_inv_code};

use crate::generated::{BuildOutcome, Fault, GenArgs, InitStop, InvFailure, OrderedWalk, Spec, SpecMeta, WithModel, parse_inv_failure_meta, rt_begin, writes_registers};
use crate::trace;
use observe::{FailedCheck, Observation, RawLog, first_action_note, mixed_violation_note, raised_note, temporal_property, undecidable_note};

#[derive(Debug)]
enum MatchStop {
    FrontierLimit(String),
    Incomplete(String),
}

impl MatchStop {
    /// Why `check` gave no answer, unless it raised an error TLC raises too
    fn check_fault(check: &str, fault: Option<Fault>) -> Option<Self> {
        let message = match fault {
            Some(Fault::Trap(trap)) if !trap.is_encoding_limit() => format!("{check} stopped: {}", trap.description()),
            Some(Fault::Overflow | Fault::Trap(_)) => format!("encoding overflow checking {check}"),
            None => format!("could not evaluate {check}"),
            Some(Fault::Eval | Fault::Module | Fault::Undefined | Fault::Unknown | Fault::Assert) => return None,
        };
        Some(Self::Incomplete(message))
    }
}

impl std::fmt::Display for MatchStop {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::FrontierLimit(message) | Self::Incomplete(message) => f.write_str(message),
        }
    }
}

impl std::error::Error for MatchStop {}

macro_rules! frontier_limit {
    ($($arg:tt)*) => { bail!(MatchStop::FrontierLimit(format!($($arg)*))) };
}

/// What `gen-cpu-conform` checks and reports
#[derive(clap::Args, Clone, Debug)]
pub struct ConformArgs {
    /// The log to check: JSON Lines or a JSON array of objects (see `observe`)
    #[arg(long, value_name = "PATH")]
    pub log: PathBuf,
    #[command(flatten)]
    pub options: MatchOptions,
}

/// How to match a sequence of observations against a CPU model
#[derive(clap::Args, Clone, Debug)]
pub struct MatchOptions {
    /// Unobserved steps of Next the system may take before each logged step
    #[arg(long, value_name = "N", default_value_t = 0)]
    pub hidden: u32,
    /// Require each observation after the first to be a step of Next: no stuttering step
    #[arg(long)]
    pub no_stutter: bool,
    /// Check neither the invariants nor the initial-state and `[][A]_v` PROPERTIES
    #[arg(long)]
    pub no_invariants: bool,
    /// The most spec states one observation may match, and one hidden step may reach
    #[arg(long, value_name = "N", default_value_t = 1 << 20, value_parser = clap::value_parser!(u64).range(1..))]
    pub max_frontier: u64,
    /// How many matched states and nearest candidates a mismatch reports
    #[arg(long, value_name = "N", default_value_t = 3)]
    pub nearest: usize,
    /// Include a full-state spec behavior matching the log when it conforms
    #[arg(long)]
    pub behavior: bool,
}

/// Checks one model's conformance to a log, `run`
pub struct Conform<'a> {
    pub args: &'a GenArgs,
    pub conform: &'a ConformArgs,
}

impl WithModel for Conform<'_> {
    type Out = Result<Value>;

    fn run<P: Spec>(self) -> Result<Value> {
        run::<P>(self.args, self.conform)
    }
}

/// How a node's state was reached
#[derive(Clone, Copy, Debug)]
enum Via {
    Init,
    Stutter,
    Slot(u32),
}

/// A state on a path to a match: matched by the observation on `line`, or reached in a
/// hidden step when `line` is `None`, at TLC's `level` (Init's states at 1)
struct Node<St> {
    state: St,
    parent: Option<usize>,
    via: Via,
    line: Option<usize>,
    level: u64,
}

/// A check failure found on one state or step
#[derive(Clone, Debug)]
struct CheckFail {
    kind: FailedCheck,
    name: String,
}

/// A failure along a path, tied to the materialized node where it occurred
#[derive(Clone, Debug)]
struct Failed {
    node: usize,
    obs_line: usize,
    kind: FailedCheck,
    name: String,
}

/// One distinct spec state in the frontier after an observation: may be reachable by a clean
/// (non-violating) path, a violating path, or both under partial observations / hidden steps
struct FrontierState {
    clean: Option<usize>,
    violated: Option<(usize, Failed)>,
    /// Distinct `(kind, name)` checks that appear as the first failure on some consistent
    /// violating behavior ending here
    failures: Vec<(FailedCheck, String)>,
}

impl FrontierState {
    fn rep_node(&self) -> usize {
        self.clean
            .or_else(|| self.violated.as_ref().map(|(id, _)| *id))
            .expect("frontier state holds at least one node")
    }
}

/// A source node in the walk DAG: a frontier index or a hidden state `tmp[i]`
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum WalkRef {
    Frontier(usize),
    Tmp(usize),
}

/// An incoming step `(from, slot)` into a hidden state in the deferred walk
#[derive(Clone, Copy, Debug)]
struct WalkEdge {
    from: WalkRef,
    slot: u32,
}

/// A hidden state reached in the deferred walk (before any invariants or action properties run)
struct WalkTmp<St> {
    state: St,
    level: u64,
    edges: Vec<WalkEdge>,
}

/// An incoming step `(from, via)` into a state matching observation `o` in the deferred walk
#[derive(Clone, Copy, Debug)]
struct MatchEdge {
    from: WalkRef,
    via: Via,
}

/// A state matching observation `o` collected in the deferred walk
struct WalkMatch<St> {
    state: St,
    level: u64,
    edges: Vec<MatchEdge>,
}

/// A clean reference during `advance`: an existing clean frontier node, or the clean half of `tmp[i]`
#[derive(Clone, Copy, Debug)]
enum CleanRef {
    Node(usize),
    Tmp(usize),
}

/// A violating reference during `advance`: an existing violated frontier node, or the violated half of `tmp[i]`
#[derive(Clone, Debug)]
enum ViolRef {
    Node { id: usize, fail: Failed },
    Tmp(usize),
}

/// How the violated half of hidden state `tmp[i]` was reached
#[derive(Clone, Debug)]
enum TmpViol {
    /// Came from a clean parent and failed `fail` on this step
    Here { parent: CleanRef, slot: u32, fail: CheckFail },
    /// Came from an already-violated parent, inheriting its earliest failure
    Inherited { parent: ViolRef, slot: u32 },
}

/// Checked reachability for a hidden state during `advance`
struct Tmp<St> {
    state: St,
    level: u64,
    clean: Option<(CleanRef, u32)>,
    violated: Option<TmpViol>,
    failures: Vec<(FailedCheck, String)>,
}

/// How the violated half of a matched state was reached in `advance`
#[derive(Clone, Debug)]
enum FoundViol {
    /// Came from a clean parent and failed `fail` on the step into this matched state
    Here { parent: CleanRef, via: Via, fail: CheckFail },
    /// Came from an already-violated parent (via a step of Next or stuttering)
    Inherited { parent: ViolRef, via: Via },
}

/// A state matching observation `o` in `advance`, holding at most one clean and one violating
/// witness
struct FoundMatch<St> {
    state: St,
    level: u64,
    clean: Option<(CleanRef, Via)>,
    violated: Option<FoundViol>,
    failures: Vec<(FailedCheck, String)>,
}

/// A step of Next in `advance`, by what the state it steps from hands on
struct ReachStep<'a> {
    /// The clean half of the source, and the check this step is the first to fail
    clean: Option<(CleanRef, Option<CheckFail>)>,
    /// The violated half of the source, and its failures
    violated: Option<&'a (ViolRef, Vec<(FailedCheck, String)>)>,
}

impl ReachStep<'_> {
    /// Adds the failures of the behaviors that take this step. The source's come before the
    /// step's own, as on the interpreter
    fn merge_into(&self, failures: &mut Vec<(FailedCheck, String)>) {
        if let Some((_, inherited)) = self.violated {
            merge_failures(failures, inherited);
        }
        if let Some((_, Some(fail))) = &self.clean {
            push_failure(failures, fail.kind, &fail.name);
        }
    }
}

impl<St> FoundMatch<St> {
    /// Keeps the first clean and the first violating witness over all steps
    fn reach(&mut self, slot: u32, step: &ReachStep<'_>) {
        let via = Via::Slot(slot);
        step.merge_into(&mut self.failures);
        match &step.clean {
            Some((parent, None)) => {
                self.clean.get_or_insert((*parent, via));
            }
            Some((parent, Some(fail))) => {
                self.violated.get_or_insert_with(|| FoundViol::Here { parent: *parent, via, fail: fail.clone() });
            }
            None => {}
        }
        if let Some((parent, _)) = step.violated {
            self.violated.get_or_insert_with(|| FoundViol::Inherited { parent: parent.clone(), via });
        }
    }
}

impl<St> Tmp<St> {
    /// Keeps the first clean and the first violating witness over all steps
    fn reach(&mut self, slot: u32, step: &ReachStep<'_>) {
        step.merge_into(&mut self.failures);
        match &step.clean {
            Some((parent, None)) => {
                self.clean.get_or_insert((*parent, slot));
            }
            Some((parent, Some(fail))) => {
                self.violated.get_or_insert_with(|| TmpViol::Here { parent: *parent, slot, fail: fail.clone() });
            }
            None => {}
        }
        if let Some((parent, _)) = step.violated {
            self.violated.get_or_insert_with(|| TmpViol::Inherited { parent: parent.clone(), slot });
        }
    }
}

/// A state a diagnosis walk reached: a node already kept, or a hidden state the walk holds
#[derive(Clone, Copy, Debug)]
enum Ref {
    Node(usize),
    Tmp(usize),
}

/// A hidden state a diagnosis walk reached at `level`, and the first step that reached it
struct NearestTmp<St> {
    state: St,
    parent: Ref,
    slot: u32,
    level: u64,
}

/// Width-erased state vector used by the single non-generic conformance engine
type State = Box<[u64]>;

type OrderedBuildVisitor<'a> = &'a mut dyn FnMut(u32, u32, BuildOutcome, &[u64]) -> bool;
type OrderedBuildsFn = fn(&[u64], OrderedBuildVisitor<'_>) -> OrderedWalk;
type CheckInitialFn = fn(
    &[u64],
    bool,
    bool,
    &'static [(&'static str, u32)],
    &mut [u64],
) -> Option<crate::check_order::InitialConformFail>;
type EvalActionPropsFn = fn(&[u64], &[u64], &mut [u64]) -> Option<crate::check_order::ActionFail>;

/// Model callbacks erased from `P: Spec` so the conformance engine compiles once across all widths
#[derive(Clone, Copy)]
struct ConformOps {
    meta: &'static SpecMeta,
    words: usize,
    writes_registers: bool,
    init: fn() -> Vec<State>,
    rt_begin: fn() -> Result<()>,
    ordered_builds: OrderedBuildsFn,
    /// Each kept build's slot and successor, for a walk that names no slot
    slots: fn(&[u64]) -> Vec<(u32, State)>,
    invariants_hold: fn(&[u64]) -> u32,
    decode_var: fn(&[u64], usize) -> Result<trace::Val>,
    vars_json: fn(&[u64]) -> Result<(Value, Value)>,
    check_initial: CheckInitialFn,
    initial_atom_fault: fn(&[u64], u32) -> Option<Fault>,
    eval_action_props: EvalActionPropsFn,
    step_fault: fn(&[u64], &[u64]) -> Option<Fault>,
}

impl ConformOps {
    fn for_spec<P: Spec>() -> Self {
        Self {
            meta: P::meta(),
            words: P::words(),
            writes_registers: writes_registers::<P>(),
            init: || P::init().iter().map(|s| s.as_ref().into()).collect(),
            rt_begin: || rt_begin::<P>(1, crate::generated::InitEffects::Upfront).map(|_| ()),
            ordered_builds: |s, f| {
                let st = P::load(s);
                P::ordered_builds(&st, &mut |b| f(b.slot, b.copies, b.outcome, b.state.as_ref()))
            },
            slots: |s| {
                let st = P::load(s);
                crate::generated::ExpandFrom::now::<P>().again(|| {
                    let mut built = Vec::new();
                    P::traced_successors(&st, &mut |slot, t| built.push((slot, t.as_ref().into())));
                    built
                })
            },
            invariants_hold: |s| {
                let st = P::load(s);
                P::invariants_hold(&st)
            },
            decode_var: |s, var| {
                let st = P::load(s);
                P::decode_var(&st, var)
            },
            vars_json: |s| {
                let st = P::load(s);
                trace::vars_json::<P>(&st)
            },
            check_initial: |s, inv, atoms, init, bits| {
                let st = P::load(s);
                crate::check_order::check_initial_conformance::<P>(&st, inv, atoms, init, bits)
            },
            initial_atom_fault: |s, atom| {
                let st = P::load(s);
                let code = crate::rt::ExpansionReads::current().replay(|| P::atom_fault(&st, &st, atom))?;
                Fault::from_code(code)
            },
            eval_action_props: |from, to, bits| {
                let a = P::load(from);
                let b = P::load(to);
                crate::check_order::eval_action_props::<P>(&a, &b, bits)
            },
            step_fault: |from, to| {
                let a = P::load(from);
                let b = P::load(to);
                let code = crate::rt::ExpansionReads::current().replay(|| P::step_fault(&a, &b))?;
                Fault::from_code(code)
            },
        }
    }
}

/// What the run checks along the log
struct Checks {
    invariants: bool,
    state_atoms: bool,
    init: &'static [(&'static str, u32)],
    action: &'static [(&'static str, u32)],
}

impl Checks {
    fn of(meta: &'static SpecMeta, skip_liveness: bool, c: &MatchOptions) -> Self {
        let live = &meta.live;
        // the model has liveness tables only when `live.on`, so no atom is read without them
        let props = !c.no_invariants && !skip_liveness && live.on;
        Self {
            invariants: !c.no_invariants && !meta.invariant_names.is_empty(),
            state_atoms: props && (!live.init.is_empty() || live.state_atoms > 0),
            init: if props { live.init } else { &[] },
            action: if props { live.action } else { &[] },
        }
    }
}

/// A deduplication key for a spec state: its own words plus level when runtime operators run
type StateKey = (Vec<u64>, u64);

/// What a state is deduplicated by: its own words, as no fingerprint may merge two states a
/// log tells apart (a VIEW or a SYMMETRY does), and its level when the model reads TLC's
/// runtime, which may give one state different successors at different levels
fn key(ops: ConformOps, s: &[u64], level: u64) -> StateKey {
    (s[..ops.words].to_vec(), if ops.meta.runtime.is_some() { level } else { 0 })
}

/// Sets the level TLC's runtime reports while the model expands a state at `level`, or
/// checks one at `level + 1`
fn at_level(level: u64) {
    crate::rt::set_thread_level(Some(level));
}

/// Each property name once, in first-seen order, as a property may contribute several checks
fn distinct<'a>(names: impl Iterator<Item = &'a str>) -> Vec<&'a str> {
    let mut out: Vec<&str> = Vec::new();
    for name in names {
        if !out.contains(&name) {
            out.push(name);
        }
    }
    out
}

fn push_failure(list: &mut Vec<(FailedCheck, String)>, kind: FailedCheck, name: &str) {
    if !list.iter().any(|(k, n)| *k == kind && n == name) {
        list.push((kind, name.to_string()));
    }
}

fn merge_failures(dst: &mut Vec<(FailedCheck, String)>, src: &[(FailedCheck, String)]) {
    for (k, n) in src {
        push_failure(dst, *k, n);
    }
}

impl CheckFail {
    fn invariant(failure: InvFailure, code: u32) -> Result<Self> {
        match failure {
            InvFailure::Violated(name) => Ok(Self { kind: FailedCheck::Invariant, name: name.into() }),
            InvFailure::EvalError(name) => Ok(Self { kind: FailedCheck::InvariantError, name: name.into() }),
            InvFailure::Overflow(name) => {
                let message = match decode_inv_code(code).and_then(|decoded| decoded.trap) {
                    Some(trap) if !trap.is_encoding_limit() => format!("invariant {name} stopped: {}", trap.description()),
                    Some(_) | None => format!("encoding overflow checking invariant {name}"),
                };
                bail!(MatchStop::Incomplete(message));
            }
        }
    }

    /// The failure of property `name`, whose evaluation met `fault`
    fn property(name: String, fault: Option<Fault>) -> Result<Self> {
        match MatchStop::check_fault(&name, fault) {
            Some(stop) => bail!(stop),
            None => Ok(Self { kind: FailedCheck::PropertyError, name }),
        }
    }
}

/// The indices into `o.vars` of the variables `s` disagrees with, all of them when `all`,
/// else at most the first
fn wrong(ops: ConformOps, o: &Observation, s: &[u64], all: bool) -> Result<Vec<usize>> {
    let mut out = Vec::new();
    for (i, v) in o.vars.iter().enumerate() {
        if !v.value.matches(&(ops.decode_var)(s, v.var)?.into()) {
            out.push(i);
            if !all {
                break;
            }
        }
    }
    Ok(out)
}

/// Whether the step `via` may take the system to observation `o`: the first observation is
/// matched against Init's states whatever action it names, as [`first_action_note`] reports
fn allowed(o: &Observation, via: Via) -> bool {
    match (&o.action, via) {
        (None, _) | (_, Via::Init) => true,
        (Some(a), Via::Slot(k)) => a.allows(k),
        (Some(_), Via::Stutter) => false,
    }
}

fn slot_name(meta: &'static SpecMeta, k: u32) -> &'static str {
    meta.slot_names.get(k as usize).copied().unwrap_or("Next")
}

/// The action `via` names, and the call with its constant arguments where it has them
fn via_names(meta: &'static SpecMeta, via: Via) -> (&'static str, Option<&'static str>) {
    match via {
        Via::Init => ("Initial predicate", None),
        Via::Stutter => ("Stuttering", None),
        Via::Slot(k) => {
            let call = slot_name(meta, k);
            (trace::op_name(call), call.contains('(').then_some(call))
        }
    }
}

/// How a step names `via`: its call with constant arguments where it has them, else its action
fn via_label(meta: &'static SpecMeta, via: Via) -> &'static str {
    let (action, call) = via_names(meta, via);
    call.unwrap_or(action)
}

fn state_json(ops: ConformOps, s: &[u64]) -> Result<Value> {
    let (vars, tla) = (ops.vars_json)(s)?;
    Ok(json!({"vars": vars, "tla": tla}))
}

/// A candidate for an observation no state matched, as the diagnosis ranks it
struct Candidate<St> {
    key: (Vec<u64>, u64),
    state: St,
    parent: Option<Ref>,
    via: Via,
    /// Indices into the observation's variables the state gets wrong
    diff: Vec<usize>,
    action_ok: bool,
}

impl<St> Candidate<St> {
    fn distance(&self) -> usize {
        self.diff.len() + usize::from(!self.action_ok)
    }

    /// How the diagnosis ranks it: by distance, then the observed action before another, and
    /// a step of Next before a stuttering step, which says less
    fn rank(&self) -> (usize, bool, bool) {
        (self.distance(), !self.action_ok, matches!(self.via, Via::Stutter))
    }
}

/// The `k` best candidates offered in order, by distance and then by order, each state once
struct Nearest<St> {
    k: usize,
    best: Vec<Candidate<St>>,
    /// The best rank each state was offered at, so a state shows once, at its best
    ranked: HashMap<(Vec<u64>, u64), (usize, bool, bool)>,
}

impl<St> Nearest<St> {
    fn new(k: usize) -> Self {
        Self { k, best: Vec::new(), ranked: HashMap::new() }
    }

    fn offer(&mut self, c: Candidate<St>) {
        let r = c.rank();
        if self.k == 0 || self.ranked.get(&c.key).is_some_and(|&seen| seen <= r) {
            return;
        }
        self.ranked.insert(c.key.clone(), r);
        self.best.retain(|b| b.key != c.key);
        // a later candidate goes after every earlier one ranked the same, so ties keep walk
        // order
        let at = self.best.iter().position(|b| b.rank() > r).unwrap_or(self.best.len());
        if at < self.k {
            self.best.insert(at, c);
            self.best.truncate(self.k);
        }
    }
}

/// What a diagnosis walk offers each state it may step to: the state, its level, the state it
/// steps from and the step
type Visit<'v, St> = dyn FnMut(&St, u64, Ref, Via) -> Result<()> + 'v;

/// The candidates a diagnosis ranked, and the hidden states their paths take
struct Diagnosis<St> {
    best: Vec<Candidate<St>>,
    tmp: Vec<NearestTmp<St>>,
}

struct Expansion<St> {
    edges: Vec<(u32, St)>,
    generated: u32,
    /// The first error that left successors out, one TLC raises too
    raised: Option<String>,
}

struct Engine<'a> {
    ops: ConformOps,
    c: &'a MatchOptions,
    init: Vec<State>,
    nodes: Vec<Node<State>>,
    checks: Checks,
    /// Successors computed
    explored: u64,
    frontier_max: usize,
    /// The first error that left out initial states or successors. What was found still shows
    /// that a log conforms, and nothing else follows from it
    raised: Option<String>,
}

/// Names the slot of each of `edges` from `slots`, the same builds in the same order, which may
/// hold a successor of several copies once. Whether they are the same builds
fn name_edges(edges: &mut [(u32, State)], slots: &[(u32, State)]) -> bool {
    let mut next = slots.iter().peekable();
    let mut last: Option<&(u32, State)> = None;
    for (slot, state) in edges {
        if let Some(named) = next.next_if(|(_, t)| t == state) {
            last = Some(named);
        }
        match last {
            Some((named, t)) if t == state => *slot = *named,
            Some(_) | None => return false,
        }
    }
    next.peek().is_none()
}

impl Engine<'_> {
    /// Stops where a missing branch could turn a mismatch or a violation into a pass
    fn complete(&self) -> Result<()> {
        match &self.raised {
            None => Ok(()),
            Some(why) => bail!(MatchStop::Incomplete(why.clone())),
        }
    }

    fn successors(&self, s: &[u64], level: u64) -> Result<Expansion<State>> {
        at_level(level);
        let mut edges = Vec::new();
        let (mut counted, mut unbuilt) = (0u32, 0u32);
        let mut raised = None;
        let mut failure = None;
        let meta = self.ops.meta;
        let named = meta.names_builds();
        let slots = if named { Vec::new() } else { (self.ops.slots)(s) };
        let walk = (self.ops.ordered_builds)(s, &mut |slot, copies, outcome, state| {
            let result = (|| -> Result<()> {
                if (named && slot as usize >= meta.slot_names.len()) || !(1..=MULT_MAX).contains(&copies) {
                    bail!("invalid successor slot or copy count");
                }
                if copies > 1 && meta.runtime.is_some_and(|rt| rt.one_worker || rt.prints) {
                    bail!(MatchStop::Incomplete("cannot repeat an effectful successor".into()));
                }
                counted = counted.checked_add(copies)
                    .ok_or_else(|| MatchStop::Incomplete("successor count overflow".into()))?;
                match outcome {
                    BuildOutcome::Kept => edges.push((slot, state.into())),
                    // a pruned state is no state of the model, so no behavior a log follows
                    // passes through it and its checks say nothing about the log
                    BuildOutcome::Intermediate | BuildOutcome::Pruned { code: 0 } => {}
                    BuildOutcome::Pruned { code } => {
                        if PrunedCheck::from_code(code).is_none() {
                            bail!("invalid check of a pruned successor ({code:#x})");
                        }
                    }
                    BuildOutcome::Failed { site: warpspec_abi::INCOMPLETE_SITE, .. } | BuildOutcome::Fork => {
                        bail!(MatchStop::Incomplete(format!("could not evaluate every successor of {}", slot_name(meta, slot))));
                    }
                    BuildOutcome::Failed { fault, .. } => {
                        let action = slot_name(meta, slot);
                        let unevaluated = format!("could not evaluate every successor of {action}");
                        let Some(fault) = FaultKind::from_code(fault) else {
                            bail!(MatchStop::Incomplete(unevaluated));
                        };
                        match fault.cause() {
                            FaultCause::Trap(trap) if !trap.is_encoding_limit() => {
                                bail!(MatchStop::Incomplete(format!("successor of {action} stopped: {}", trap.description())));
                            }
                            FaultCause::Trap(_) | FaultCause::EncodingLimit => {
                                bail!(MatchStop::Incomplete(format!("encoding overflow computing a successor of {action}")));
                            }
                            FaultCause::EvalError
                            | FaultCause::AssertFalse
                            | FaultCause::ModuleError
                            | FaultCause::UndefinedIdent
                            | FaultCause::UnknownError => {
                                raised.get_or_insert(unevaluated);
                            }
                        }
                        match fault.stage() {
                            // Next raised before it gave a successor
                            FaultStage::Next => unbuilt += copies,
                            FaultStage::Constraint | FaultStage::ActionConstraint => {}
                        }
                    }
                }
                Ok(())
            })();
            failure = result.err();
            failure.is_some()
        });
        if let Some(error) = failure {
            return Err(error);
        }
        match walk {
            OrderedWalk::Malformed => bail!("malformed ordered successor walk"),
            OrderedWalk::Missing => bail!("model lacks an ordered successor walk"),
            OrderedWalk::Walked(n) if n != counted || n == u32::MAX => {
                bail!("incomplete successor count");
            }
            OrderedWalk::Walked(_) => {}
        }
        if !named && !name_edges(&mut edges, &slots) {
            bail!(MatchStop::Incomplete("the model's walks disagree on the successors of a state".into()));
        }
        Ok(Expansion { edges, generated: counted - unbuilt, raised })
    }

    /// Count generated copies only when advancing the log, before frontier deduplication
    fn expand(&mut self, s: &[u64], level: u64) -> Result<Vec<(u32, State)>> {
        let expansion = self.successors(s, level)?;
        if self.raised.is_none() {
            self.raised = expansion.raised;
        }
        self.explored = self.explored.checked_add(u64::from(expansion.generated))
            .ok_or_else(|| MatchStop::Incomplete("total successor count overflow".into()))?;
        Ok(expansion.edges)
    }

    fn max(&self) -> usize {
        usize::try_from(self.c.max_frontier).unwrap_or(usize::MAX)
    }

    fn nearest_state<'a>(&'a self, r: Ref, tmp: &'a [NearestTmp<State>]) -> (&'a [u64], u64) {
        match r {
            Ref::Node(id) => (&self.nodes[id].state, self.nodes[id].level),
            Ref::Tmp(i) => (&tmp[i].state, tmp[i].level),
        }
    }

    /// Checks an initial state in TLC's order: temporal atoms, invariants, then initial-state
    /// properties
    fn check_initial(&self, s: &[u64], state_bits: &mut [u64]) -> Result<Option<CheckFail>> {
        if let Some(fail) = (self.ops.check_initial)(
            s,
            self.checks.invariants,
            self.checks.state_atoms,
            self.checks.init,
            state_bits,
        ) {
            let (kind, name) = match fail {
                crate::check_order::InitialConformFail::TemporalAtom(a)
                | crate::check_order::InitialConformFail::PropertyError(a) => {
                    let name = atom_property(self.ops.meta, self.checks.init, a);
                    return CheckFail::property(name, (self.ops.initial_atom_fault)(s, a)).map(Some);
                }
                crate::check_order::InitialConformFail::Invariant(code) => {
                    return CheckFail::invariant(parse_inv_failure_meta(self.ops.meta, code)?, code).map(Some);
                }
                crate::check_order::InitialConformFail::Property(p) => (FailedCheck::Initial, p.to_string()),
            };
            return Ok(Some(CheckFail { kind, name }));
        }
        Ok(None)
    }

    /// Checks a non-stuttering step `from -> to` (at `parent_level`) in TLC's order:
    /// invariants on `to`, then `[][A]_v` action properties on `from -> to`
    fn check_step(&self, from: &[u64], to: &[u64], parent_level: u64, step_bits: &mut [u64]) -> Result<Option<CheckFail>> {
        if self.checks.invariants {
            // the model checks a state at the level of the state it steps from
            at_level(parent_level);
            let code = (self.ops.invariants_hold)(to);
            if code != 0 {
                return CheckFail::invariant(parse_inv_failure_meta(self.ops.meta, code)?, code).map(Some);
            }
        }
        if !self.checks.action.is_empty() {
            at_level(parent_level);
            if let Some(fail) = (self.ops.eval_action_props)(from, to, step_bits) {
                let (kind, name) = match fail {
                    crate::check_order::ActionFail::Error(k) => {
                        let name = self.checks.action[k].0;
                        return CheckFail::property(name.to_owned(), (self.ops.step_fault)(from, to)).map(Some);
                    }
                    crate::check_order::ActionFail::Violated(k) => (FailedCheck::Action, self.checks.action[k].0.to_string()),
                };
                return Ok(Some(CheckFail { kind, name }));
            }
        }
        Ok(None)
    }

    /// Materializes a clean hidden path into `self.nodes`
    fn keep_clean(&mut self, r: CleanRef, tmp: &[Option<Tmp<State>>], kept_clean: &mut HashMap<usize, usize>) -> usize {
        match r {
            CleanRef::Node(id) => id,
            CleanRef::Tmp(i) => {
                if let Some(&id) = kept_clean.get(&i) {
                    return id;
                }
                let t = tmp[i].as_ref().expect("CleanRef::Tmp always points to a useful hidden state");
                let (parent_ref, slot) = t.clean.expect("CleanRef::Tmp always has a clean step");
                let state = t.state.clone();
                let level = t.level;
                let parent = self.keep_clean(parent_ref, tmp, kept_clean);
                self.nodes.push(Node { state, parent: Some(parent), via: Via::Slot(slot), line: None, level });
                let id = self.nodes.len() - 1;
                kept_clean.insert(i, id);
                id
            }
        }
    }

    /// Materializes a violating hidden path into `self.nodes`, returning `(node_id, earliest_fail)`
    fn keep_violated(
        &mut self,
        r: &ViolRef,
        obs_line: usize,
        tmp: &[Option<Tmp<State>>],
        kept_clean: &mut HashMap<usize, usize>,
        kept_viol: &mut HashMap<usize, (usize, Failed)>,
    ) -> (usize, Failed) {
        match r {
            ViolRef::Node { id, fail } => (*id, fail.clone()),
            ViolRef::Tmp(i) => {
                if let Some(res) = kept_viol.get(i) {
                    return res.clone();
                }
                let t = tmp[*i].as_ref().expect("ViolRef::Tmp always points to a useful hidden state");
                let viol = t.violated.as_ref().expect("ViolRef::Tmp always has a violated step");
                let state = t.state.clone();
                let level = t.level;
                let (parent, slot, fail_here) = match viol {
                    TmpViol::Here { parent, slot, fail } => (self.keep_clean(*parent, tmp, kept_clean), *slot, Err(fail.clone())),
                    TmpViol::Inherited { parent, slot } => {
                        let (p, f) = self.keep_violated(parent, obs_line, tmp, kept_clean, kept_viol);
                        (p, *slot, Ok(f))
                    }
                };
                self.nodes.push(Node { state, parent: Some(parent), via: Via::Slot(slot), line: None, level });
                let id = self.nodes.len() - 1;
                let fail = match fail_here {
                    Ok(f) => f,
                    Err(cf) => Failed { node: id, obs_line, kind: cf.kind, name: cf.name },
                };
                kept_viol.insert(*i, (id, fail.clone()));
                (id, fail)
            }
        }
    }

    /// Advances `frontier` to the spec states matching observation `o` (via stuttering unless
    /// `--no-stutter`, or via `Next` after up to `--hidden` hidden steps), tracking clean and
    /// violating reachability separately per state so a violation is reported only when every
    /// consistent behavior fails a check.
    ///
    /// `hidden == 0` and `--no-invariants` runs stream checks directly in
    /// `O(frontier + hidden * layer)` memory without storing transition edge lists. Runs with
    /// `--hidden > 0` and checks enabled walk first and then check only the useful hidden
    /// subgraph (caching each transition so none is checked twice), so a dead-end hidden
    /// state never runs a check: neither its register writes nor its evaluation errors or
    /// encoding overflows can change the verdict, as in the interpreter
    fn advance(&mut self, frontier: &[FrontierState], o: &Observation, step_bits: &mut [u64]) -> Result<Vec<FrontierState>> {
        let has_checks = self.checks.invariants || !self.checks.action.is_empty();
        if self.c.hidden > 0 && has_checks {
            self.advance_deferred(frontier, o, step_bits)
        } else {
            self.advance_streaming(frontier, o, step_bits)
        }
    }

    /// Materializes `found` into `self.nodes` and returns the next frontier
    fn materialize_found(&mut self, found: Vec<FoundMatch<State>>, tmp: &[Option<Tmp<State>>], obs_line: usize) -> Vec<FrontierState> {
        let mut kept_clean: HashMap<usize, usize> = HashMap::new();
        let mut kept_viol: HashMap<usize, (usize, Failed)> = HashMap::new();
        let mut matched = Vec::with_capacity(found.len());
        for m in found {
            let clean = m.clean.map(|(c_ref, via)| {
                let parent = self.keep_clean(c_ref, tmp, &mut kept_clean);
                self.nodes.push(Node { state: m.state.clone(), parent: Some(parent), via, line: Some(obs_line), level: m.level });
                self.nodes.len() - 1
            });
            let violated = m.violated.map(|fv| match fv {
                FoundViol::Here { parent, via, fail } => {
                    let parent = self.keep_clean(parent, tmp, &mut kept_clean);
                    self.nodes.push(Node { state: m.state.clone(), parent: Some(parent), via, line: Some(obs_line), level: m.level });
                    let id = self.nodes.len() - 1;
                    (id, Failed { node: id, obs_line, kind: fail.kind, name: fail.name })
                }
                FoundViol::Inherited { parent, via } => {
                    let (parent, fail) = self.keep_violated(&parent, obs_line, tmp, &mut kept_clean, &mut kept_viol);
                    self.nodes.push(Node { state: m.state.clone(), parent: Some(parent), via, line: Some(obs_line), level: m.level });
                    let id = self.nodes.len() - 1;
                    (id, fail)
                }
            });
            matched.push(FrontierState { clean, violated, failures: m.failures });
        }
        matched
    }

    /// Streaming two-color advance: retains at most one clean and one violating witness per
    /// matched or hidden state (`O(frontier + hidden * layer)` memory) and reuses each step's
    /// check result when the target both matches the observation and enters a hidden layer
    fn advance_streaming(&mut self, frontier: &[FrontierState], o: &Observation, step_bits: &mut [u64]) -> Result<Vec<FrontierState>> {
        let ops = self.ops;
        let hidden = self.c.hidden;
        let max = self.max();
        let mut found: Vec<FoundMatch<State>> = Vec::new();
        let mut found_at: HashMap<(Vec<u64>, u64), usize> = HashMap::new();

        let ensure_found = |found: &mut Vec<FoundMatch<State>>, found_at: &mut HashMap<(Vec<u64>, u64), usize>, state: State, level: u64| -> Result<usize> {
            let k = key(ops, &state, level);
            if let Some(&idx) = found_at.get(&k) {
                return Ok(idx);
            }
            if found.len() >= max {
                frontier_limit!("more than --max-frontier {max} spec states match log line {}; observe more variables, or raise --max-frontier", o.line);
            }
            let idx = found.len();
            found.push(FoundMatch { state, level, clean: None, violated: None, failures: Vec::new() });
            found_at.insert(k, idx);
            Ok(idx)
        };

        if !self.c.no_stutter && allowed(o, Via::Stutter) {
            for fs in frontier {
                let rep = fs.rep_node();
                let (state, level) = (self.nodes[rep].state.clone(), self.nodes[rep].level);
                if !wrong(ops, o, &state, false)?.is_empty() {
                    continue;
                }
                let idx = ensure_found(&mut found, &mut found_at, state, level)?;
                if let Some(cid) = fs.clean
                    && found[idx].clean.is_none()
                {
                    found[idx].clean = Some((CleanRef::Node(cid), Via::Stutter));
                }
                if let Some((vid, ref fail)) = fs.violated {
                    merge_failures(&mut found[idx].failures, &fs.failures);
                    if found[idx].violated.is_none() {
                        found[idx].violated = Some(FoundViol::Inherited {
                            parent: ViolRef::Node { id: vid, fail: fail.clone() },
                            via: Via::Stutter,
                        });
                    }
                }
            }
        }

        let mut tmp: Vec<Option<Tmp<State>>> = Vec::new();
        let mut layer: Vec<WalkRef> = (0..frontier.len()).map(WalkRef::Frontier).collect();

        for depth in 0..=hidden {
            let mut seen: HashMap<(Vec<u64>, u64), usize> = HashMap::new();
            let mut next: Vec<WalkRef> = Vec::new();
            for wr in layer {
                let (s, level, clean_ref, viol_src) = match wr {
                    WalkRef::Frontier(fi) => {
                        let fs = &frontier[fi];
                        let rep = fs.rep_node();
                        (
                            self.nodes[rep].state.clone(),
                            self.nodes[rep].level,
                            fs.clean.map(CleanRef::Node),
                            fs.violated
                                .as_ref()
                                .map(|(id, f)| (ViolRef::Node { id: *id, fail: f.clone() }, fs.failures.clone())),
                        )
                    }
                    WalkRef::Tmp(ti) => {
                        let t = tmp[ti].as_ref().expect("streaming hidden state is populated");
                        (
                            t.state.clone(),
                            t.level,
                            t.clean.as_ref().map(|_| CleanRef::Tmp(ti)),
                            t.violated.as_ref().map(|_| (ViolRef::Tmp(ti), t.failures.clone())),
                        )
                    }
                };
                for (k, t) in self.expand(&s, level)? {
                    let next_level = level + 1;
                    let matches_obs = allowed(o, Via::Slot(k)) && wrong(ops, o, &t, false)?.is_empty();
                    let need_hidden = depth < hidden;
                    if !matches_obs && !need_hidden {
                        continue;
                    }
                    let step = ReachStep {
                        clean: match clean_ref {
                            Some(parent) => Some((parent, self.check_step(&s, &t, level, step_bits)?)),
                            None => None,
                        },
                        violated: viol_src.as_ref(),
                    };
                    if matches_obs {
                        let idx = ensure_found(&mut found, &mut found_at, t.clone(), next_level)?;
                        found[idx].reach(k, &step);
                    }
                    if need_hidden {
                        let tk = key(ops, &t, next_level);
                        let ti = match seen.entry(tk) {
                            Entry::Occupied(e) => *e.get(),
                            Entry::Vacant(e) => {
                                if next.len() >= max {
                                    frontier_limit!(
                                        "more than --max-frontier {} states lie {} hidden step(s) past the states matched before log line {}; observe more variables, lower --hidden, or raise --max-frontier",
                                        self.c.max_frontier,
                                        depth + 1,
                                        o.line
                                    );
                                }
                                let i = tmp.len();
                                e.insert(i);
                                tmp.push(Some(Tmp { state: t, level: next_level, clean: None, violated: None, failures: Vec::new() }));
                                next.push(WalkRef::Tmp(i));
                                i
                            }
                        };
                        let slot_tmp = tmp[ti].as_mut().expect("streaming hidden state is populated");
                        slot_tmp.reach(k, &step);
                    }
                }
            }
            layer = next;
        }

        Ok(self.materialize_found(found, &tmp, o.line))
    }

    /// Deferred two-stage advance for `--hidden > 0` with checks enabled: walks first, marks
    /// only hidden states leading to a match as useful, and checks each useful transition at
    /// most once via `edge_cache`
    fn advance_deferred(&mut self, frontier: &[FrontierState], o: &Observation, step_bits: &mut [u64]) -> Result<Vec<FrontierState>> {
        let ops = self.ops;
        let hidden = self.c.hidden;
        let max = self.max();
        let mut matches: Vec<WalkMatch<State>> = Vec::new();
        let mut match_at: HashMap<(Vec<u64>, u64), usize> = HashMap::new();

        let ensure_match = |matches: &mut Vec<WalkMatch<State>>, match_at: &mut HashMap<(Vec<u64>, u64), usize>, state: State, level: u64| -> Result<usize> {
            let k = key(ops, &state, level);
            if let Some(&idx) = match_at.get(&k) {
                return Ok(idx);
            }
            if matches.len() >= max {
                frontier_limit!("more than --max-frontier {max} spec states match log line {}; observe more variables, or raise --max-frontier", o.line);
            }
            let idx = matches.len();
            matches.push(WalkMatch { state, level, edges: Vec::new() });
            match_at.insert(k, idx);
            Ok(idx)
        };

        // Pure walk stage (stuttering, then 0..=hidden steps of Next)
        if !self.c.no_stutter && allowed(o, Via::Stutter) {
            for (fi, fs) in frontier.iter().enumerate() {
                let rep = fs.rep_node();
                let (state, level) = (self.nodes[rep].state.clone(), self.nodes[rep].level);
                if wrong(ops, o, &state, false)?.is_empty() {
                    let idx = ensure_match(&mut matches, &mut match_at, state, level)?;
                    matches[idx].edges.push(MatchEdge { from: WalkRef::Frontier(fi), via: Via::Stutter });
                }
            }
        }

        let mut walk_tmp: Vec<WalkTmp<State>> = Vec::new();
        let mut layer: Vec<WalkRef> = (0..frontier.len()).map(WalkRef::Frontier).collect();

        for depth in 0..=hidden {
            let mut seen: HashMap<(Vec<u64>, u64), usize> = HashMap::new();
            let mut next: Vec<WalkRef> = Vec::new();
            for wr in layer {
                let (s, level) = match wr {
                    WalkRef::Frontier(fi) => {
                        let rep = frontier[fi].rep_node();
                        (self.nodes[rep].state.clone(), self.nodes[rep].level)
                    }
                    WalkRef::Tmp(ti) => (walk_tmp[ti].state.clone(), walk_tmp[ti].level),
                };
                for (k, t) in self.expand(&s, level)? {
                    let next_level = level + 1;
                    if allowed(o, Via::Slot(k)) && wrong(ops, o, &t, false)?.is_empty() {
                        let idx = ensure_match(&mut matches, &mut match_at, t.clone(), next_level)?;
                        matches[idx].edges.push(MatchEdge { from: wr, via: Via::Slot(k) });
                    }
                    if depth < hidden {
                        let tk = key(ops, &t, next_level);
                        match seen.entry(tk) {
                            Entry::Occupied(e) => {
                                walk_tmp[*e.get()].edges.push(WalkEdge { from: wr, slot: k });
                            }
                            Entry::Vacant(e) => {
                                if next.len() >= max {
                                    frontier_limit!(
                                        "more than --max-frontier {} states lie {} hidden step(s) past the states matched before log line {}; observe more variables, lower --hidden, or raise --max-frontier",
                                        self.c.max_frontier,
                                        depth + 1,
                                        o.line
                                    );
                                }
                                let ti = walk_tmp.len();
                                e.insert(ti);
                                walk_tmp.push(WalkTmp { state: t, level: next_level, edges: vec![WalkEdge { from: wr, slot: k }] });
                                next.push(WalkRef::Tmp(ti));
                            }
                        }
                    }
                }
            }
            layer = next;
        }

        if matches.is_empty() {
            return Ok(Vec::new());
        }

        // Backward reachability: mark only hidden states that lie on at least one path to a match
        let mut useful = vec![false; walk_tmp.len()];
        let mut stack: Vec<usize> = matches
            .iter()
            .flat_map(|m| m.edges.iter())
            .filter_map(|e| match e.from {
                WalkRef::Tmp(ti) => Some(ti),
                WalkRef::Frontier(_) => None,
            })
            .collect();
        while let Some(ti) = stack.pop() {
            if std::mem::replace(&mut useful[ti], true) {
                continue;
            }
            for e in &walk_tmp[ti].edges {
                if let WalkRef::Tmp(p) = e.from {
                    stack.push(p);
                }
            }
        }

        // Cache each transition's check result by `(from, to_key)` so a step that both matches
        // `o` and leads to a later match is never evaluated twice
        let mut edge_cache: HashMap<(WalkRef, StateKey), Option<CheckFail>> = HashMap::new();

        // Forward two-color check pass over useful hidden states (already in layer order)
        let mut tmp: Vec<Option<Tmp<State>>> = (0..walk_tmp.len()).map(|_| None).collect();
        for (ti, wt) in walk_tmp.iter().enumerate() {
            if !useful[ti] {
                continue;
            }
            let dst_key = key(ops, &wt.state, wt.level);
            let mut clean: Option<(CleanRef, u32)> = None;
            let mut violated: Option<TmpViol> = None;
            let mut failures: Vec<(FailedCheck, String)> = Vec::new();
            for edge in &wt.edges {
                let (src_state, src_level, clean_ref, viol_src) = match edge.from {
                    WalkRef::Frontier(fi) => {
                        let fs = &frontier[fi];
                        let rep = fs.rep_node();
                        (
                            &self.nodes[rep].state,
                            self.nodes[rep].level,
                            fs.clean.map(CleanRef::Node),
                            fs.violated
                                .as_ref()
                                .map(|(id, f)| (ViolRef::Node { id: *id, fail: f.clone() }, fs.failures.clone())),
                        )
                    }
                    WalkRef::Tmp(p) => {
                        let pt = tmp[p].as_ref().expect("parent hidden state in earlier layer is already checked");
                        (
                            &pt.state,
                            pt.level,
                            pt.clean.as_ref().map(|_| CleanRef::Tmp(p)),
                            pt.violated.as_ref().map(|_| (ViolRef::Tmp(p), pt.failures.clone())),
                        )
                    }
                };
                if let Some((_, ref v_fails)) = viol_src {
                    merge_failures(&mut failures, v_fails);
                }
                if let Some(c_ref) = clean_ref {
                    let ck = (edge.from, dst_key.clone());
                    let step_fail = match edge_cache.get(&ck) {
                        Some(cached) => cached.clone(),
                        None => {
                            let res = self.check_step(src_state, &wt.state, src_level, step_bits)?;
                            edge_cache.insert(ck, res.clone());
                            res
                        }
                    };
                    match step_fail {
                        None => {
                            if clean.is_none() {
                                clean = Some((c_ref, edge.slot));
                            }
                        }
                        Some(cf) => {
                            push_failure(&mut failures, cf.kind, &cf.name);
                            if violated.is_none() {
                                violated = Some(TmpViol::Here { parent: c_ref, slot: edge.slot, fail: cf });
                            }
                        }
                    }
                }
                if let Some((v_ref, _)) = viol_src
                    && violated.is_none()
                {
                    violated = Some(TmpViol::Inherited { parent: v_ref, slot: edge.slot });
                }
            }
            tmp[ti] = Some(Tmp { state: wt.state.clone(), level: wt.level, clean, violated, failures });
        }

        // Matched-state check pass and frontier materialization
        let mut found = Vec::with_capacity(matches.len());
        for wm in matches {
            let dst_key = key(ops, &wm.state, wm.level);
            let mut clean: Option<(CleanRef, Via)> = None;
            let mut violated: Option<FoundViol> = None;
            let mut failures: Vec<(FailedCheck, String)> = Vec::new();
            for edge in wm.edges {
                let (src_state, src_level, clean_ref, viol_src) = match edge.from {
                    WalkRef::Frontier(fi) => {
                        let fs = &frontier[fi];
                        let rep = fs.rep_node();
                        (
                            &self.nodes[rep].state,
                            self.nodes[rep].level,
                            fs.clean.map(CleanRef::Node),
                            fs.violated
                                .as_ref()
                                .map(|(id, f)| (ViolRef::Node { id: *id, fail: f.clone() }, fs.failures.clone())),
                        )
                    }
                    WalkRef::Tmp(p) => {
                        let pt = tmp[p].as_ref().expect("useful hidden state is already checked");
                        (
                            &pt.state,
                            pt.level,
                            pt.clean.as_ref().map(|_| CleanRef::Tmp(p)),
                            pt.violated.as_ref().map(|_| (ViolRef::Tmp(p), pt.failures.clone())),
                        )
                    }
                };
                if matches!(edge.via, Via::Stutter) {
                    // a stuttering step repeats a state already checked
                    if let Some(c_ref) = clean_ref
                        && clean.is_none()
                    {
                        clean = Some((c_ref, Via::Stutter));
                    }
                    if let Some((v_ref, v_fails)) = viol_src {
                        merge_failures(&mut failures, &v_fails);
                        if violated.is_none() {
                            violated = Some(FoundViol::Inherited { parent: v_ref, via: Via::Stutter });
                        }
                    }
                } else {
                    if let Some((_, ref v_fails)) = viol_src {
                        merge_failures(&mut failures, v_fails);
                    }
                    if let Some(c_ref) = clean_ref {
                        let ck = (edge.from, dst_key.clone());
                        let step_fail = match edge_cache.get(&ck) {
                            Some(cached) => cached.clone(),
                            None => {
                                let res = self.check_step(src_state, &wm.state, src_level, step_bits)?;
                                edge_cache.insert(ck, res.clone());
                                res
                            }
                        };
                        match step_fail {
                            None => {
                                if clean.is_none() {
                                    clean = Some((c_ref, edge.via));
                                }
                            }
                            Some(cf) => {
                                push_failure(&mut failures, cf.kind, &cf.name);
                                if violated.is_none() {
                                    violated = Some(FoundViol::Here { parent: c_ref, via: edge.via, fail: cf });
                                }
                            }
                        }
                    }
                    if let Some((v_ref, _)) = viol_src
                        && violated.is_none()
                    {
                        violated = Some(FoundViol::Inherited { parent: v_ref, via: edge.via });
                    }
                }
            }
            found.push(FoundMatch { state: wm.state, level: wm.level, clean, violated, failures });
        }
        Ok(self.materialize_found(found, &tmp, o.line))
    }

    /// Offers `visit` every state `frontier` may step to for mismatch diagnosis
    fn walk_nearest(&self, frontier: &[usize], o: &Observation, visit: &mut Visit<'_, State>) -> Result<Vec<NearestTmp<State>>> {
        let ops = self.ops;
        let hidden = self.c.hidden;
        let mut tmp: Vec<NearestTmp<State>> = Vec::new();
        if !self.c.no_stutter {
            for &id in frontier {
                let n = &self.nodes[id];
                visit(&n.state, n.level, Ref::Node(id), Via::Stutter)?;
            }
        }
        let mut layer: Vec<Ref> = frontier.iter().map(|&id| Ref::Node(id)).collect();
        for depth in 0..=hidden {
            let mut seen: HashMap<(Vec<u64>, u64), usize> = HashMap::new();
            let mut next = Vec::new();
            for r in layer {
                let (s, level) = self.nearest_state(r, &tmp);
                for (k, t) in self.successors(s, level)?.edges {
                    visit(&t, level + 1, r, Via::Slot(k))?;
                    if depth == hidden {
                        continue;
                    }
                    let tk = key(ops, &t, level + 1);
                    if let Entry::Vacant(e) = seen.entry(tk) {
                        e.insert(tmp.len());
                        tmp.push(NearestTmp { state: t, parent: r, slot: k, level: level + 1 });
                        next.push(Ref::Tmp(tmp.len() - 1));
                        if next.len() > self.max() {
                            frontier_limit!(
                                "more than --max-frontier {} states lie {} hidden step(s) past the states matched before log line {}; observe more variables, lower --hidden, or raise --max-frontier",
                                self.c.max_frontier,
                                depth + 1,
                                o.line
                            );
                        }
                    }
                }
            }
            layer = next;
        }
        Ok(tmp)
    }

    /// The path to node `id` as trace steps, from its initial state
    fn trace(&self, id: usize) -> Result<Value> {
        let mut path = vec![id];
        while let Some(p) = self.nodes[*path.last().expect("never empty")].parent {
            path.push(p);
        }
        path.reverse();
        let mut steps = Vec::with_capacity(path.len());
        for (i, &n) in path.iter().enumerate() {
            let node = &self.nodes[n];
            let (action, call) = via_names(self.ops.meta, node.via);
            let mut step = state_json(self.ops, &node.state)?;
            step["state"] = json!(i + 1);
            step["line"] = json!(node.line);
            step["action"] = json!(action);
            if let Some(c) = call {
                step["call"] = json!(c);
            }
            steps.push(step);
        }
        Ok(Value::Array(steps))
    }

    /// The candidates nearest to `o`: Init's states for the first observation, else the
    /// states the walk from `frontier` reaches, with the hidden states it took to them
    fn nearest(&mut self, frontier: Option<&[FrontierState]>, o: &Observation) -> Result<Diagnosis<State>> {
        let ops = self.ops;
        let mut near = Nearest::new(self.c.nearest);
        let mut offer = |t: &State, level: u64, parent: Option<Ref>, via: Via| -> Result<()> {
            let diff = wrong(ops, o, t, true)?;
            near.offer(Candidate { key: key(ops, t, level), state: t.clone(), parent, via, diff, action_ok: allowed(o, via) });
            Ok(())
        };
        let tmp = match frontier {
            None => {
                for s in &self.init {
                    offer(s, 1, None, Via::Init)?;
                }
                Vec::new()
            }
            // the walk is a second one over these states, so it writes no register again
            Some(f) => {
                let ids: Vec<usize> = f.iter().map(FrontierState::rep_node).collect();
                let was = crate::rt::mute(crate::rt::Mute::All);
                let w = self.walk_nearest(&ids, o, &mut |t, level, r, via| offer(t, level, Some(r), via));
                crate::rt::mute(was);
                w?
            }
        };
        Ok(Diagnosis { best: near.best, tmp })
    }

    /// The report of observation `o`, which no state reached from `frontier` matches (Init's
    /// states when `frontier` is `None`)
    fn mismatch(&mut self, frontier: Option<&[FrontierState]>, prev_line: Option<usize>, o: &Observation) -> Result<Value> {
        let ops = self.ops;
        let meta = ops.meta;
        let Diagnosis { best, tmp } = self.nearest(frontier, o)?;
        let expected: serde_json::Map<String, Value> = o.vars.iter().map(|v| (meta.var_names[v.var].to_string(), v.raw.clone())).collect();
        let mut nearest = Vec::with_capacity(best.len());
        let mut from_node = None;
        for c in &best {
            // the steps from a matched state to the candidate, hidden ones first
            let mut steps = vec![c.via];
            let mut r = c.parent;
            while let Some(Ref::Tmp(i)) = r {
                steps.push(Via::Slot(tmp[i].slot));
                r = Some(tmp[i].parent);
            }
            steps.reverse();
            let from = match r {
                Some(Ref::Node(id)) => Some(id),
                _ => None,
            };
            from_node = from_node.or(from);
            let diff = c
                .diff
                .iter()
                .map(|&i| -> Result<Value> {
                    let v = &o.vars[i];
                    let actual = (ops.decode_var)(&c.state, v.var)?;
                    let mut tla = String::new();
                    actual.write_tla(&mut tla);
                    Ok(json!({"var": meta.var_names[v.var], "expected": v.raw, "actual": actual.to_json(), "actual_tla": tla}))
                })
                .collect::<Result<Vec<_>>>()?;
            let (action, call) = via_names(meta, c.via);
            let mut entry = json!({
                "distance": c.distance(),
                "action": action,
                "action_matches": c.action_ok,
                "steps": steps.iter().map(|&v| via_label(meta, v)).collect::<Vec<_>>(),
                "state": state_json(ops, &c.state)?,
                "diff": diff,
            });
            if let Some(c) = call {
                entry["call"] = json!(c);
            }
            if let Some(f) = from {
                entry["from_line"] = json!(self.nodes[f].line);
            }
            nearest.push(entry);
        }

        let mut out = json!({
            "line": o.line,
            "expected": {"vars": expected, "action": o.action.as_ref().map(|a| a.name.clone())},
            "nearest": nearest,
        });
        match frontier {
            None => out["init_states"] = json!(self.init.len()),
            Some(f) => {
                let shown = f.iter().take(self.c.nearest).map(|fs| state_json(ops, &self.nodes[fs.rep_node()].state)).collect::<Result<Vec<_>>>()?;
                out["last_matched"] = json!({"line": prev_line, "total": f.len(), "states": shown});
                let trace_to = from_node.or_else(|| f.first().map(FrontierState::rep_node));
                if let Some(id) = trace_to {
                    out["trace"] = self.trace(id)?;
                }
            }
        }
        Ok(out)
    }

    /// The report of failure `f`, found checking the states that observation `f.obs_line`
    /// matched and the paths to them
    fn violation(&self, f: &Failed) -> Result<Value> {
        let node = &self.nodes[f.node];
        Ok(json!({
            "line": f.obs_line,
            "hidden": node.line.is_none(),
            "kind": f.kind,
            "name": f.name,
            "trace": self.trace(f.node)?,
        }))
    }
}

/// The property checked on the atom `atom`, among `props` or the temporal ones conform does
/// not check, or a label for it
fn atom_property(meta: &'static SpecMeta, props: &[(&str, u32)], atom: u32) -> String {
    let live = &meta.live;
    props
        .iter()
        .find(|(_, a)| *a == atom)
        .map(|(p, _)| p.to_string())
        .or_else(|| live.atom_names.get(atom as usize).map(|a| temporal_property(a.split(':').next().unwrap_or(a))))
        .unwrap_or_else(|| format!("property atom {atom}"))
}

/// Restores what TLC's runtime muted, and the level it reports, when the run ends
struct Runtime(crate::rt::Mute);

impl Drop for Runtime {
    fn drop(&mut self) {
        crate::rt::mute(self.0);
        crate::rt::set_thread_level(None);
    }
}

/// Checks the log `c.log` against the model `P`
pub fn run<P: Spec>(args: &GenArgs, c: &ConformArgs) -> Result<Value> {
    let text = std::fs::read_to_string(&c.log).wrap_err_with(|| format!("read the log {}", c.log.display()))?;
    let mut options = c.options.clone();
    options.behavior |= !args.trace.no_trace;
    let log = match RawLog::parse(&text) {
        Ok(log) => log,
        Err(e) => return Ok(log_error(e)),
    };
    Match { log: &log, options: &options, skip_liveness: args.skip_liveness }.run::<P>()
}

fn log_error(error: observe::LogError) -> Value {
    json!({"status": "log_error", "log_error": error})
}

/// A captured log and the checks selected for this model
pub struct Match<'a> {
    pub log: &'a RawLog,
    pub options: &'a MatchOptions,
    pub skip_liveness: bool,
}

impl WithModel for Match<'_> {
    type Out = Result<Value>;

    fn run<P: Spec>(self) -> Result<Value> {
        walk::<P>(self.log, self.options, self.skip_liveness)
    }
}

/// Classify stops after the value arena has had the chance to discard an answer
pub(crate) fn reply(result: Result<Value>) -> Result<Value> {
    result.or_else(|error| {
        let stop = match error.downcast_ref::<crate::HostStop>() {
            Some(stop) if stop.reason == warpspec_abi::StopReason::Unsettled => {
                MatchStop::Incomplete(stop.message.clone())
            }
            _ => error.downcast::<MatchStop>()?,
        };
        match stop {
            MatchStop::FrontierLimit(message) => Ok(json!({"status":"limit", "message":message})),
            MatchStop::Incomplete(message) => Ok(json!({"status":"incomplete", "message":message})),
        }
    })
}

fn walk<P: Spec>(raw: &RawLog, c: &MatchOptions, skip_liveness: bool) -> Result<Value> {
    walk_ops(ConformOps::for_spec::<P>(), raw, c, skip_liveness)
}

fn walk_ops(ops: ConformOps, raw: &RawLog, c: &MatchOptions, skip_liveness: bool) -> Result<Value> {
    let start = Instant::now();
    let meta = ops.meta;
    // a log the spec's names do not resolve is the caller's to fix, which the report says
    // apart from the runner's own errors
    let log = match raw.resolve(meta.var_names, meta.slot_names) {
        Ok(log) => log,
        Err(e) => return Ok(log_error(e)),
    };
    let checks = Checks::of(meta, skip_liveness, c);
    let raised = match meta.init_error {
        None => None,
        // the states Init gave before the error are still initial states
        Some(InitStop::Eval(why) | InitStop::Generation { message: why, .. }) => Some(why.to_string()),
        Some(InitStop::View | InitStop::Constraint(_)) => {
            bail!(MatchStop::Incomplete("incomplete initial state enumeration".into()));
        }
    };
    let mut notes: Vec<String> = first_action_note(&log.steps[0]).into_iter().collect();
    let unchecked = distinct(meta.live.checks.iter().map(|(p, _, _)| *p));
    // TLC's runtime as the search starts: the ASSUMEs' and Init's register writes done, their
    // prints muted, as conform reports only its verdict
    let _runtime = Runtime(crate::rt::mute(crate::rt::Mute::Prints));
    (ops.rt_begin)()?;
    if ops.writes_registers {
        notes.push("the model writes TLC's registers with TLCSet as it steps, so a register it reads holds what conform's own order of steps left there, which need not be the order of the system's or of TLC's search".to_string());
    }
    let checked_props = distinct(checks.init.iter().chain(checks.action).map(|(p, _)| *p));
    let total_checked = (if checks.invariants { meta.invariant_names.len() } else { 0 }) + checked_props.len();
    // retain the first occurrence in TLC order, including for nearest-state ties
    let mut seen: HashSet<Vec<u64>> = HashSet::new();
    let init: Vec<State> = (ops.init)().into_iter().filter(|s| seen.insert(s[..ops.words].to_vec())).collect();
    drop(seen);
    let mut e = Engine { ops, c, init, nodes: Vec::new(), checks, explored: 0, frontier_max: 0, raised };

    let live = &meta.live;
    let mut state_bits = vec![0u64; live.state_atoms.div_ceil(64).max(1)];
    let mut step_bits = vec![0u64; live.step_atoms.div_ceil(64).max(1)];

    let first = &log.steps[0];
    let mut initial = Vec::new();
    for s in e.init.clone() {
        if wrong(ops, first, &s, false)?.is_empty() {
            if initial.len() >= e.max() {
                frontier_limit!("more than --max-frontier {} initial states match log line {}; observe more variables, or raise --max-frontier", c.max_frontier, first.line);
            }
            let check = e.check_initial(&s, &mut state_bits)?;
            e.nodes.push(Node { state: s, parent: None, via: Via::Init, line: Some(first.line), level: 1 });
            let id = e.nodes.len() - 1;
            let fs = match check {
                None => FrontierState { clean: Some(id), violated: None, failures: Vec::new() },
                Some(cf) => {
                    let failures = vec![(cf.kind, cf.name.clone())];
                    let fail = Failed { node: id, obs_line: first.line, kind: cf.kind, name: cf.name };
                    FrontierState { clean: None, violated: Some((id, fail)), failures }
                }
            };
            initial.push(fs);
        }
    }

    let mut matched = 0usize;
    let mut outcome = json!({"verdict": "conforms"});
    let mut frontier: Vec<FrontierState> = Vec::new();
    for (i, o) in log.steps.iter().enumerate() {
        let next = if i == 0 { std::mem::take(&mut initial) } else { e.advance(&frontier, o, &mut step_bits)? };
        if next.is_empty() {
            e.complete()?;
            let (verdict, prev, prev_line) = if i == 0 {
                ("init_mismatch", None, None)
            } else {
                ("transition_mismatch", Some(frontier.as_slice()), Some(log.steps[i - 1].line))
            };
            outcome = json!({"verdict": verdict, "mismatch": e.mismatch(prev, prev_line, o)?});
            break;
        }
        frontier = next;
        matched += 1;
        e.frontier_max = e.frontier_max.max(frontier.len());
        // report a violation only when every consistent behavior up to this observation fails
        if frontier.iter().all(|fs| fs.clean.is_none()) {
            e.complete()?;
            let mut all_failures: Vec<(FailedCheck, String)> = Vec::new();
            for fs in &frontier {
                merge_failures(&mut all_failures, &fs.failures);
            }
            if all_failures.len() > 1 {
                notes.push(mixed_violation_note(o.line, &all_failures));
            }
            let (_, fail) = frontier.iter().find_map(|fs| fs.violated.as_ref()).expect("non-empty frontier without clean paths has a violation");
            outcome = json!({"verdict": "violation", "violation": e.violation(fail)?});
            break;
        }
    }

    let conforms = outcome["verdict"] == "conforms";
    if conforms {
        notes.extend(e.raised.as_deref().map(raised_note));
        let mut undecidable: Vec<(FailedCheck, String)> = Vec::new();
        for fs in &frontier {
            merge_failures(&mut undecidable, &fs.failures);
        }
        for (kind, name) in &undecidable {
            notes.push(undecidable_note(*kind, name, total_checked > 1));
        }
    }
    let mut report = json!({
        "observations": log.steps.len(),
        "matched": matched,
        "hidden": c.hidden,
        "stutter": !c.no_stutter,
        "explored": e.explored,
        "frontier_max": e.frontier_max,
        "frontier": if conforms { frontier.len() } else { 0 },
        "seconds": start.elapsed().as_secs_f64(),
        "checked": {"invariants": if e.checks.invariants { meta.invariant_names.to_vec() } else { Vec::new() }, "properties": checked_props},
        "unchecked_properties": unchecked,
        "notes": notes,
    });
    if conforms
        && c.behavior
        && let Some(clean_id) = frontier.iter().find_map(|fs| fs.clean)
    {
        report["behavior"] = e.trace(clean_id)?;
    }
    if let (Some(r), Value::Object(o)) = (report.as_object_mut(), outcome) {
        r.extend(o);
    }
    Ok(json!({"status": if conforms { "ok" } else { "nonconforming" }, "conform": report}))
}

#[cfg(test)]
pub(crate) mod test_support {
    use super::*;

    /// A model without invariants checks none, as one with them does under `--no-invariants`
    #[cfg(warpspec_repo_models)]
    #[test]
    fn a_model_without_invariants_checks_none() {
        use crate::generated::{trace_diehard, trace_overflow};

        fn checked<P: Spec>(no_invariants: bool) -> bool {
            let c = MatchOptions { hidden: 0, no_stutter: true, no_invariants, max_frontier: 1, nearest: 1, behavior: false };
            Checks::of(P::meta(), false, &c).invariants
        }
        assert!(trace_overflow::INVARIANT_NAMES.is_empty());
        assert!(!checked::<trace_overflow::Params>(false));
        assert!(!checked::<trace_overflow::Params>(true));
        assert!(checked::<trace_diehard::Params>(false));
        assert!(!checked::<trace_diehard::Params>(true));
    }

    type Row = (u32, Vec<(u32, [u64; 1])>);

    pub(crate) fn expansion<P: Spec<St = [u64; 1]>>() -> Result<Row> {
        let c = MatchOptions { hidden: 0, no_stutter: true, no_invariants: false, max_frontier: 1, nearest: 1, behavior: false };
        let engine = Engine {
            ops: ConformOps::for_spec::<P>(),
            c: &c,
            init: vec![],
            nodes: vec![],
            checks: Checks::of(P::meta(), false, &c),
            explored: 0,
            frontier_max: 0,
            raised: None,
        };
        let expansion = engine.successors(&[0], 1)?;
        Ok((expansion.generated, expansion.edges.into_iter().map(|(k, s)| (k, [s[0]])).collect()))
    }
}
