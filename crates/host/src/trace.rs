//! Shortest counterexample traces for generated models
//!
//! The checking runs record nothing a trace needs, so they stay as fast as before. When a
//! run stops on a failed invariant, a deadlock or an overflow computing a successor,
//! `reconstruct` explores the model again on the CPU through `warpspec_trace`'s shared
//! breadth-first search, the one every backend's trace goes through, only to the depth where
//! it stopped; this module only feeds it what Next emits ([`HostExpand`]). The first state
//! that fails the way the run reported then leads back to an initial state through its
//! parents, which is a shortest path, and each step's action is the slot `trace::successors`
//! names for it, under the registers the search expanded its state with. A failure on a
//! state CONSTRAINT or ACTION_CONSTRAINT prunes ends the path in that state, which the search
//! never keeps: the slot's own values for it, or Init's for a pruned initial state
//!
//! The run stops at the first depth where any state fails, so no state fails the same way at
//! a shallower depth, and the breadth-first search meets the reported failure at that depth
//! first. Within a depth the path ends at the first failing state in level order, which does
//! not depend on the thread count

use std::collections::{BTreeMap, HashSet};
use std::hash::{BuildHasherDefault, Hasher};
use std::sync::atomic::{AtomicUsize, Ordering};

use color_eyre::eyre::{Result, bail, eyre};
use serde_json::{Map, Value, json};

use warpspec_abi::trace_recovery::{self as tr, ExpandedState, TraceFailure, EvalErrorSite, RecoveryPhase, StepEvidence, RecoveryFailureKind};
use warpspec_abi::check_order::CheckMode;
use crate::generated::{TraceArgs, TraceRebuild, ExpandFrom, Failed, Fault, FpKey, GenSink, InitReplay, InvFailure, NextOverflow, OverflowAction, Spec, Stage};
use warpspec_trace::{End as SharedEnd, Expand, Expansion, Goal, Keep, PrunedEnd as SharedPruned, PrunedKid, Reached as SearchReached, Seen, States, reconstruct_goals};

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
struct MissingValue;

impl std::fmt::Display for MissingValue {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("decoder produced no value")
    }
}

impl std::error::Error for MissingValue {}

/// The fingerprints are hashes already, so a set uses them as they are: a 64-bit key is its
/// own hash, and a 128-bit key's is its low word turned half way round beside its high word,
/// two independent hashes whose every bit the table's index and tag bits see
#[derive(Default)]
pub(crate) struct FpHasher(u64);

impl Hasher for FpHasher {
    fn finish(&self) -> u64 {
        self.0
    }

    fn write(&mut self, _: &[u8]) {
        unreachable!("only fingerprint keys, whole u64 words, are hashed");
    }

    #[inline(always)]
    fn write_u64(&mut self, x: u64) {
        self.0 = self.0.rotate_left(32) ^ x;
    }
}

/// A set of fingerprint keys of one width ([`crate::generated::Spec::Fp`])
pub(crate) type FpSet<K> = HashSet<K, BuildHasherDefault<FpHasher>>;

/// A map from fingerprint keys of one width
pub(crate) type FpMap<K, V> = std::collections::HashMap<K, V, BuildHasherDefault<FpHasher>>;

/// What stopped the run, which the trace leads to
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Target {
    /// A state (kept or pruned, in TLC emission order) whose `invariants_hold` code is this
    /// nonzero code
    Invariant(u32),
    /// A kept state whose `invariants_hold` code is this nonzero code
    KeptInvariant(u32),
    /// A pruned successor whose `invariants_hold` code is this nonzero code
    PrunedInvariant(u32),
    /// A state Next generates no successor from
    Deadlock,
    /// A state one of whose successors holds a value outside the state encoding
    Overflow,
    /// A PROPERTY conjunct that is no temporal formula, false on a behavior a simulation
    /// walked: a state predicate on its initial state, or a `[][A]_v` conjunct on its last
    /// step. Only rendered, never searched for
    Property(PropertyKind, &'static str),
    /// The named liveness atom, whose evaluation raised an error as TLC's search expanded
    /// the path's last state. Only rendered, never searched for
    Atom(&'static str),
}

impl Target {
    /// For an invariant target: `(code, allow_kept, allow_pruned)`
    fn inv_filter(self) -> Option<(u32, bool, bool)> {
        match self {
            Self::Invariant(c) => Some((c, true, true)),
            Self::KeptInvariant(c) => Some((c, true, false)),
            Self::PrunedInvariant(c) => Some((c, false, true)),
            Self::Deadlock | Self::Overflow | Self::Property(..) | Self::Atom(_) => None,
        }
    }
}

/// A PROPERTY conjunct a behavior violates outside the temporal checks
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PropertyKind {
    /// A state predicate, false on the behavior's initial state
    Initial,
    /// A `[][A]_v` conjunct, false on the behavior's last step
    Action,
}

impl PropertyKind {
    /// The `kind` the run's JSON gives the violation, as the liveness pass names it
    pub fn name(self) -> &'static str {
        match self {
            PropertyKind::Initial => "initial",
            PropertyKind::Action => "action",
        }
    }
}

/// A pruned state a path ends in, which no level holds
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PrunedEnd {
    /// The successor slot `slot` builds from the path's last state with its cursor at `it`
    Successor { slot: u32, it: Vec<u64>, reads: crate::rt::ExpansionReads },
    /// The initial state at this index of `SpecMeta::init_pruned`
    Init(usize),
}

impl PrunedEnd {
    pub(crate) fn successor(slot: u32, it: &[u64]) -> Self {
        Self::Successor { slot, it: it.to_vec(), reads: crate::rt::ExpansionReads::current() }
    }
}

/// A shortest path from an initial state to a state that fails as `target` says
#[derive(Debug)]
pub struct Path<St> {
    /// The failing expansion reads the search registers, not those left by TLC recovery
    pub(crate) expansion: ExpandFrom,
    pub target: Target,
    pub states: Vec<St>,
    /// The slot that takes `states[i]` to `states[i + 1]`
    pub slots: Vec<u32>,
    /// Where the last state sits in its level, in the breadth-first search's order; None for
    /// a path the depth-first search took from its stack
    pub end: Option<usize>,
    /// The pruned state that fails, after `states`, when no kept state does
    pub pruned: Option<PrunedEnd>,
    /// How TLC recovers `states[i + 1]` from `states[i]` by its fingerprint, for each step
    pub recover: Vec<Recover>,
}

/// What TLC meets recovering a trace state from the one before it by fingerprint
/// (`Tool.getState(fp, s)`): it generates the successors of each action in turn, without
/// CONSTRAINT or ACTION_CONSTRAINT, and fingerprints each until one matches
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Recover {
    /// Upper bound on the largest action TLC reaches, including any pruned successors
    pub generated: u64,
    /// Whether TLC surely finds the step's state as the search did: under VIEW or SYMMETRY
    /// no pruned successor, whose fingerprint the search never took, comes before the one
    /// that matches, where TLC may fail evaluating its VIEW or recover that pruned state
    /// instead
    pub found: bool,
    /// Whether a successor of any action failed to build
    pub failed: bool,
}

impl Recover {
    /// What the compiled walk proves about the action TLC rebuilt
    fn evidence(self, cap: u64) -> StepEvidence {
        if self.failed {
            StepEvidence::Undetermined(tr::Uncertainty::RaisedClass)
        } else if self.generated > cap {
            StepEvidence::Undetermined(tr::Uncertainty::MaxSetSize)
        } else if !self.found {
            StepEvidence::Undetermined(tr::Uncertainty::PrunedTwin)
        } else {
            StepEvidence::Clean
        }
    }
}

/// Where a slot sits against the action TLC rebuilds a trace's last step up to, the one
/// that builds the successor the trace ends at
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Reach {
    /// TLC builds it: it is in that action or in one before it
    Built,
    /// TLC stops before it: it is in a later action
    Skipped,
    /// A later slot of the same name, which may be in that action or in a later one TLC
    /// gives the same name, as the model does not say how TLC splits Next
    Unknown,
}

impl Reach {
    /// A packed fork proves the cap was crossed only in an action TLC builds
    pub(crate) fn exceeds_cap(self, site: Option<u64>, cap: u64) -> bool {
        self == Self::Built && site == Some(warpspec_abi::FORK_SITE) && cap <= u64::from(warpspec_abi::MULT_MAX)
    }

    pub(crate) fn in_model(meta: &crate::generated::SpecMeta, slot: u32, k: u32) -> Self {
        match (meta.tlc_action_ids.get(slot as usize), meta.tlc_action_ids.get(k as usize)) {
            (Some(a), Some(b)) if slot <= k || a == b => Self::Built,
            (Some(_), Some(_)) => Self::Skipped,
            _ => Self::of(meta.slot_names, slot, k),
        }
    }

    /// Where slot `slot` sits against slot `k`, which builds the trace's last state. Slots
    /// split TLC's actions further but carry their names, so a slot up to `k` is built and
    /// only a later slot of another name is surely skipped; a slot the model names no action
    /// for, such as `NO_SLOT`, may be in any
    pub(crate) fn of(names: &[&str], slot: u32, k: u32) -> Self {
        match (names.get(slot as usize), names.get(k as usize)) {
            _ if slot <= k => Self::Built,
            (Some(a), Some(b)) if a != b => Self::Skipped,
            _ => Self::Unknown,
        }
    }
}

/// Whether TLC surely rebuilds a trace's last step, from `from` to the successor slot `k`
/// builds. TLC finds that successor (`TLCTrace.printTrace` through `Tool.getState`) by
/// generating Next's actions one after another, each in full and without CONSTRAINT or
/// ACTION_CONSTRAINT, up to the one that builds it, into a `StateVec` that takes at most
/// `cap` successors: an error building any of them, or more than `cap` successors of one,
/// fails the rebuild with that error. False where the model cannot tell. Next runs again at
/// `from`'s TLC level `level`, from the registers `regs` its expansion started with, printing
/// nothing and leaving the registers as they were
pub(crate) fn rebuilds_last_step<P: Spec>(from: &P::St, regs: &ExpandFrom, level: u64, k: u32, cap: u64) -> bool {
    crate::rt::at_level(level, || action_fits::<P>(from, regs, k, cap)) == StepEvidence::Clean
}

fn action_fits<P: Spec>(from: &P::St, regs: &ExpandFrom, k: u32, cap: u64) -> StepEvidence {
    let names = P::meta().slot_names;
    match regs.again(|| P::next_overflow_action(from, PrunedChecks::Checked)) {
        NextOverflow::None => {}
        NextOverflow::Action(OverflowAction::Slot { slot, .. }) if Reach::in_model(P::meta(), slot, k) == Reach::Skipped => {}
        NextOverflow::Action(OverflowAction::Slot { slot, site, .. }) if Reach::in_model(P::meta(), slot, k).exceeds_cap(site, cap) =>
            return StepEvidence::FailsLikeTlc(RecoveryFailureKind::TooManyNextStates),
        NextOverflow::Action(_) | NextOverflow::Unknown => return StepEvidence::Undetermined(tr::Uncertainty::RaisedClass),
    }
    #[derive(Default)]
    struct Count {
        generated: u64,
        kept: u64,
        failed: u64,
    }
    impl<St> GenSink<St> for Count {
        fn generated(&mut self) {
            self.generated += 1;
        }
        fn emit(&mut self, _: &St) {
            self.kept += 1;
        }
        fn overflow(&mut self) {
            self.failed += 1;
        }
        fn pruned(&mut self, _: u32) {}
    }
    let mut count = Count::default();
    regs.again(|| P::successors(from, false, &mut count));
    if count.generated <= cap {
        return StepEvidence::Clean;
    }
    // the kept successors of each name TLC may build, more than any one of its actions of
    // that name generates
    let mut by_name: Vec<(_, u64)> = Vec::new();
    regs.again(|| P::traced_successors(from, &mut |slot, _| {
        if Reach::in_model(P::meta(), slot, k) == Reach::Skipped {
            return;
        }
        let name = names.get(slot as usize).map(|_| P::meta().action_key(slot));
        match by_name.iter_mut().find(|(n, _)| *n == name) {
            Some((_, c)) => *c = c.saturating_add(1),
            None => by_name.push((name, 1)),
        }
    }));
    let most = by_name.iter().map(|&(_, c)| c).max().unwrap_or(0);
    // `Tool.getNextStates` runs no constraint, so the pruned copies, whose action the count
    // does not say, enter the `StateVec` too
    let pruned = count.generated.saturating_sub(count.failed).saturating_sub(count.kept);
    if most.saturating_add(pruned) <= cap { StepEvidence::Clean }
    else { StepEvidence::Undetermined(tr::Uncertainty::MaxSetSize) }
}

/// Whether TLC surely recovers the initial state `first` as the search found it. TLC finds it
/// (`Tool.getState(fp)`) by generating Init's states in order, with no CONSTRAINT, and taking
/// the first that fingerprints alike: under VIEW or SYMMETRY, an earlier state the CONSTRAINT
/// pruned, whose fingerprint the search never took, may fingerprint alike or fail its VIEW.
/// The model lists only the states the CONSTRAINT keeps, so any other initial state Init
/// generates before `first` makes it unsure
fn init_found<P: Spec>(first: &P::St) -> bool {
    let meta = P::meta();
    if !(meta.view || meta.symmetry) {
        return true;
    }
    let init = P::init();
    let fp = P::fp(first);
    let Some(k) = init.iter().position(|s| P::fp(s) == fp) else {
        return false;
    };
    match meta.init_replay {
        InitReplay::Indexed(_) => {
            // the states Init generated before `first`, each kept, so in `init()`
            let at = meta.init_replay.place(k);
            (0..init.len()).filter(|&j| meta.init_replay.place(j) < at).count() == at as usize
        }
        // a model that gives no places in Init's order
        InitReplay::AllBeforeFirstCheck => meta.init_generated == init.len() as u64,
    }
}

/// Check the action that built the held successor, independent of prefix recovery
fn final_action<P: Spec>(p: &Path<P::St>, cap: u64, overflow: Option<OverflowAction>) -> StepEvidence {
    let regs = ExpandFrom::now::<P>();
    let check = |from: &P::St, level, slot| crate::rt::at_level(level, || action_fits::<P>(from, &regs, slot, cap));
    let missing = StepEvidence::NotGathered;
    match (&p.pruned, p.target) {
        (Some(PrunedEnd::Successor { slot, .. }), _) => {
            p.states.last().map_or(missing, |from| check(from, p.states.len() as u64, *slot))
        }
        (None, Target::Overflow) => match (p.states.last(), overflow) {
            (Some(from), Some(OverflowAction::Slot { slot, stage, .. })) if stage.is_pruning() =>
                check(from, p.states.len() as u64, slot),
            _ => missing,
        },
        (Some(PrunedEnd::Init(_)), _) | (None, Target::Deadlock | Target::Atom(_)) => missing,
        (None, Target::Invariant(_) | Target::KeptInvariant(_) | Target::PrunedInvariant(_) | Target::Property(..)) => {
            match (p.states.len(), p.slots.last()) {
                (n, Some(&k)) if n >= 2 => check(&p.states[n - 2], (n - 1) as u64, k),
                _ => missing,
            }
        }
    }
}

/// Budget for hidden evidence, allowing for the frontier, parent links and fingerprint table
pub(crate) fn recovery_limit<P: Spec>(display: u64) -> u64 {
    let budget = crate::memory::available().map_or(256 << 20, |n| (n / 8).min(256 << 20));
    let per_state = 2 * std::mem::size_of::<P::St>() as u64 + 128;
    display.max(budget / per_state)
}

/// A model unable to reconstruct or decode the trace can still run on the interpreter
pub(crate) fn unsupported(e: color_eyre::Report) -> crate::HostStop {
    crate::HostStop::trace_recovery(format!("cannot recover TLC's trace: {e:#}"))
}

/// The search owns plain BFS's observation of the final action. Continued search must
/// check the action again before it can group failures
pub(crate) enum SearchRecovery {
    Bfs(Option<TraceRebuild>, tr::StorageMode, tr::DeadlockAfterError),
    Continue(tr::StorageMode, tr::DeadlockAfterError),
}

fn path_overflow<P: Spec>(p: &Path<P::St>, checks: PrunedChecks) -> Option<OverflowAction> {
    if !matches!(p.target, Target::Overflow) {
        return None;
    }
    let last = p.states.last()?;
    p.expansion.again(|| overflow_from::<P>(last, p.states.len(), checks))
}

/// An encoding limit has a diagnostic path, not a counterexample TLC rebuilds
pub(crate) fn bfs_emission<P: Spec>(p: &Path<P::St>, inv: Option<InvFailure>, t: TraceArgs, checks: PrunedChecks, stop: &mut crate::generated::Stopped, storage: tr::StorageMode, limited: bool) -> tr::TraceEmission {
    let overflow = path_overflow::<P>(p, checks);
    if matches!(overflow, Some(OverflowAction::Slot { fault: Fault::Overflow, .. })) || matches!(inv, Some(InvFailure::Overflow(_))) {
        // a packed trace ends at the source of an incomplete successor. It
        // cannot reproduce the prints TLC repeats rebuilding the missing state
        if matches!(overflow, Some(OverflowAction::Slot { site: Some(warpspec_abi::INCOMPLETE_SITE), .. }))
            && P::meta().runtime.is_some_and(|r| r.prints) {
            return tr::TraceEmission::StopUnresolved(tr::UnresolvedRecoveryReason::EffectsNotReplayed);
        }
        return if t.no_trace {
            tr::TraceEmission::Suppressed
        } else if limited {
            tr::TraceEmission::LimitNotice
        } else {
            tr::TraceEmission::Print { extent: tr::TraceExtent::Full, passes: tr::RecoveryPasses::Once }
        };
    }
    let after = if stop.then_deadlocked { tr::DeadlockAfterError::Reported } else { tr::DeadlockAfterError::NotReported };
    let decision = decide_path::<P>(p, inv, t, SearchRecovery::Bfs(stop.rebuild, storage, after), overflow);
    let Some(lines) = diagnostic::<P>(p, t, checks, &decision, stop.keep_call_stack, || overflow) else {
        return tr::TraceEmission::StopUnresolved(tr::UnresolvedRecoveryReason::EffectsNotReplayed);
    };
    stop.stack_prints = lines;
    let rebuild = &mut stop.rebuild;
    if decision.outcome().exits_run() {
        return tr::TraceEmission::StopUnresolved(tr::UnresolvedRecoveryReason::NotTlcStates);
    }
    if let tr::TraceRecoveryOutcome::FailedLikeTlc(failure) = decision.outcome()
        && failure.phase() == RecoveryPhase::FinalActionRebuild
    {
        match failure.kind() {
            RecoveryFailureKind::RecoveredNull => *rebuild = Some(TraceRebuild::RecoveredNull),
            RecoveryFailureKind::NullSuccessor => *rebuild = Some(TraceRebuild::NullSuccessor),
            RecoveryFailureKind::TooManyNextStates => *rebuild = Some(TraceRebuild::TooManyNextStates),
            RecoveryFailureKind::EvalFault(_) | RecoveryFailureKind::NoMatchingInitialState
            | RecoveryFailureKind::NoMatchingTransition | RecoveryFailureKind::PrunedByConstraint
            | RecoveryFailureKind::PrunedSymmetryTwin | RecoveryFailureKind::ActionSplitAmbiguous => {}
        }
    }
    decision.emission_for(decision.plan().context().display, limited)
}

/// Settle a reconstructed path before formatting it or selecting one example of a kind
pub(crate) fn decide<P: Spec>(p: &Path<P::St>, inv: Option<InvFailure>, t: TraceArgs, search: SearchRecovery) -> tr::DecidedRecovery {
    decide_path::<P>(p, inv, t, search, path_overflow::<P>(p, PrunedChecks::Checked))
}

/// A diagnostic pass must preserve the worker's totals in either breadth-first mode
fn diagnostic<P: Spec>(p: &Path<P::St>, t: TraceArgs, checks: PrunedChecks, decision: &tr::DecidedRecovery, stack: crate::check_order::KeepCallStack, action: impl FnOnce() -> Option<OverflowAction>) -> Option<Vec<String>> {
    if !P::meta().runtime.is_some_and(|r| r.prints) && !crate::generated::writes_registers::<P>() { return Some(Vec::new()); }
    let tr::StackReplay::Actions(origin) = decision.stack_replay(stack) else { return Some(Vec::new()); };
    let meta = P::meta();
    let mutable = crate::generated::writes_registers::<P>();
    let (parents, fault) = match origin {
        tr::ReplayOrigin::BeforeAdmission { .. } => {
            let expected @ OverflowAction::Slot { .. } = action()? else { return None; };
            (p.states.as_slice(), Some(expected))
        }
        tr::ReplayOrigin::Check => {
            let (_, parents) = p.states.split_last()?;
            (parents, None)
        }
    };
    let from = parents.last()?;
    // a changed expansion may admit an unseen state. Without the worker's
    // table only the held path proves membership. A fixed prefix ending in
    // the same fault has already gone through the worker's checks
    if let Some(expected) = fault {
        if mutable && overflow_from::<P>(from, parents.len(), checks) != Some(expected) { return None; }
    } else if p.pruned.is_some() || meta.live.on || meta.view || mutable {
        return None;
    }
    // inline checks can stop a printing action too soon unless each
    // action builds just one slot. A pure Next has no such ordering risk
    let singleton_actions = !meta.tlc_action_ids.is_empty()
        && meta.tlc_action_ids.windows(2).all(|w| w[0] != w[1]);
    if fault.is_none() && !singleton_actions && !meta.runtime?.recovery?.through.is_empty() {
        return None;
    }
    let (_, mut lines) = crate::rt::capture_recovery(|| {
        let membership = if fault.is_none() && singleton_actions && decision.plan().context().mode == CheckMode::Bfs {
            Membership::Through(p.states.last()?)
        } else if fault.is_some() && !mutable {
            Membership::WorkerPrefix
        } else {
            Membership::Path(&p.states)
        };
        let mut sink = DiagnosticPass::new(membership);
        crate::rt::expand_begin();
        crate::rt::at_level(parents.len() as u64, || P::successors(from, false, &mut sink));
        // generated slots check constraints inline. TLC builds a whole action
        // first, discarding all its checks if expansion fails. The failing slot
        // itself sends generated before overflow; disabled slots send neither
        if let Some(OverflowAction::Slot { slot, stage, .. }) = fault
            && (stage.is_pruning() || sink.generated != 1)
        {
            let i = slot as usize;
            let ids = meta.tlc_action_ids;
            let id = ids.get(i)?;
            if ids[..=i].windows(2).any(|w| w[0] == w[1]) || ids.get(i + 1) == Some(id) {
                return None;
            }
        }
        let complete = match sink.end {
            DiagnosticEnd::Raised => fault.is_some(),
            DiagnosticEnd::Running | DiagnosticEnd::Violated => fault.is_none()
                && !matches!(sink.membership, Membership::Through(_)) && sink.kept > 0
                && sink.generated.checked_sub(sink.kept) == Some(u64::from(sink.end == DiagnosticEnd::Violated))
                && sink.generated <= t.max_set_size,
        };
        (complete && !sink.unknown).then_some(())
    })?;
    if matches!(origin, tr::ReplayOrigin::BeforeAdmission { recover_again: true }) {
        let search = SearchRecovery::Continue(decision.plan().context().storage, tr::DeadlockAfterError::NotReported);
        let (again, trace) = crate::rt::PrintLog::collect(true, || decide::<P>(p, None, t, search));
        if again.outcome() != decision.outcome() { return None; }
        lines.extend(trace.into_lines());
    }
    Some(lines)
}

/// Which worker admissions are still provable after recovery
enum Membership<'a, St> {
    WorkerPrefix,
    // the worker admitted every kept state through the failing successor
    Through(&'a St),
    PastCheck,
    Path(&'a [St]),
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum DiagnosticEnd {
    Running,
    Raised,
    Violated,
}

/// Evidence from a generated expansion, whose slots can continue past a fault
struct DiagnosticPass<'a, St> {
    membership: Membership<'a, St>,
    generated: u64,
    kept: u64,
    unknown: bool,
    end: DiagnosticEnd,
}

impl<'a, St> DiagnosticPass<'a, St> {
    fn new(membership: Membership<'a, St>) -> Self {
        Self { membership, generated: 0, kept: 0, unknown: false, end: DiagnosticEnd::Running }
    }
    fn finish(&mut self, end: DiagnosticEnd) {
        if self.end == DiagnosticEnd::Running {
            self.end = end;
            crate::rt::halt();
        }
    }
}

impl<St: AsRef<[u64]>> GenSink<St> for DiagnosticPass<'_, St> {
    fn generated(&mut self) {
        if self.end == DiagnosticEnd::Running { self.generated = self.generated.saturating_add(1); }
    }
    fn emit(&mut self, state: &St) {
        if self.end != DiagnosticEnd::Running { return; }
        self.kept = self.kept.saturating_add(1);
        let seen = match self.membership {
            Membership::WorkerPrefix => true,
            Membership::Through(last) => {
                if last.as_ref() == state.as_ref() { self.membership = Membership::PastCheck; }
                true
            }
            Membership::PastCheck => false,
            Membership::Path(states) => states.iter().any(|s| s.as_ref() == state.as_ref()),
        };
        // without membership evidence we cannot rule out an invariant or a queue insertion
        self.unknown |= tr::ReplayVisit::admitted(seen).invariant().is_some();
    }
    fn pruned(&mut self, code: u32) {
        if self.end != DiagnosticEnd::Running { return; }
        // TLC checks pruned states even though kept states in the prefix
        // are seen. A false invariant ends the ordinary diagnostic pass
        if matches!(self.membership, Membership::PastCheck)
            && matches!(crate::generated::PrunedFail::parse(code), crate::generated::PrunedFail::Invariant { fatal: false, .. }) {
            self.finish(DiagnosticEnd::Violated);
        } else {
            self.unknown = true;
        }
    }
    fn overflow(&mut self) {
        self.finish(DiagnosticEnd::Raised);
    }
}

/// Under -continue the repeated error recovers its trace a second time
pub(crate) fn continued_diagnostic<P: Spec>(p: &Path<P::St>, t: TraceArgs, decision: &tr::DecidedRecovery) -> Result<Vec<String>> {
    let checks = PrunedChecks::Checked;
    diagnostic::<P>(p, t, checks, decision, crate::check_order::KeepCallStack::Kept, || path_overflow::<P>(p, checks))
        .ok_or_else(|| crate::HostStop::unresolved_recovery(tr::UnresolvedRecoveryReason::EffectsNotReplayed).into())
}

fn decide_path<P: Spec>(p: &Path<P::St>, inv: Option<InvFailure>, t: TraceArgs, search: SearchRecovery, overflow: Option<OverflowAction>) -> tr::DecidedRecovery {
    let (mode, storage, after) = match search {
        SearchRecovery::Bfs(_, storage, after) => (CheckMode::Bfs, storage, after),
        SearchRecovery::Continue(storage, after) => (CheckMode::Continue, storage, after),
    };
    let expanded = if p.fingerprint_steps().is_empty() { ExpandedState::Initial } else { ExpandedState::Reached };
    let failure = match p.target {
        Target::Deadlock => TraceFailure::Deadlock(expanded),
        Target::Overflow if matches!(overflow, Some(OverflowAction::Slot { stage, .. }) if stage.is_pruning()) => {
            TraceFailure::EvalError(EvalErrorSite::SuccessorConstraint(expanded))
        }
        Target::Overflow if matches!(overflow, Some(OverflowAction::Slot { site: Some(warpspec_abi::INCOMPLETE_SITE), .. })) => {
            TraceFailure::EvalError(EvalErrorSite::SuccessorUnassigned(expanded))
        }
        Target::Overflow | Target::Atom(_) => {
            TraceFailure::EvalError(EvalErrorSite::Expansion(expanded, after))
        }
        Target::Property(..) if p.len() == 1 => TraceFailure::InitialProperty,
        Target::Property(..) => TraceFailure::ActionProperty(expanded),
        _ if matches!(inv, Some(InvFailure::EvalError(_))) => {
            TraceFailure::EvalError(if p.len() == 1 { EvalErrorSite::InitialState } else { EvalErrorSite::SuccessorCheck(expanded) })
        }
        _ => TraceFailure::Invariant(if p.len() == 1 {
            tr::InvariantSite::InitialState
        } else {
            tr::InvariantSite::Successor(expanded)
        }),
    };
    let meta = P::meta();
    let plan = tr::plan_trace_recovery(&tr::RecoveryContext {
        mode,
        storage,
        failure,
        engine_states: tr::StateSource::RecoveredFromFingerprint,
        // generated models do not distinguish the two kinds of pruning
        features: tr::SpecFeatures {
            view: meta.view,
            symmetry: meta.symmetry,
            constraint: meta.pruned_checks || meta.init_generated > P::init().len() as u64,
            action_constraint: meta.pruned_checks,
        },
        display: if t.no_trace { tr::TraceDisplayPolicy::Omitted } else { tr::TraceDisplayPolicy::Truncated },
    });
    let mut pass = tr::PassEvidence::NOT_REQUIRED;

    if plan.performs(RecoveryPhase::PrefixRecovery)
        && let Some((last, prefix)) = p.fingerprint_steps().split_last()
    {
        pass.prefix = if p.states.first().is_some_and(init_found::<P>) {
            prefix.iter().map(|r| r.evidence(t.max_set_size)).find(|&e| e != StepEvidence::Clean).unwrap_or(StepEvidence::Clean)
        } else {
            StepEvidence::Undetermined(tr::Uncertainty::PrunedTwin)
        };
        pass.last_state = last.evidence(t.max_set_size);
    }
    if plan.performs(RecoveryPhase::FinalActionRebuild) {
        pass.final_step = match search {
            SearchRecovery::Bfs(Some(TraceRebuild::NullSuccessor | TraceRebuild::RecoveredNull), ..) => StepEvidence::FailsLikeTlc(RecoveryFailureKind::NullSuccessor),
            SearchRecovery::Bfs(Some(TraceRebuild::Raised(r)), ..) => StepEvidence::FailsLikeTlc(RecoveryFailureKind::EvalFault(r.kind())),
            SearchRecovery::Bfs(Some(TraceRebuild::TooManyNextStates), ..) => {
                StepEvidence::FailsLikeTlc(RecoveryFailureKind::TooManyNextStates)
            }
            SearchRecovery::Bfs(Some(TraceRebuild::Unknown), ..) => StepEvidence::Undetermined(tr::Uncertainty::RaisedClass),
            SearchRecovery::Bfs(None, ..) | SearchRecovery::Continue(..) => {
                final_action::<P>(p, t.max_set_size, overflow)
            }
        };
    }
    let mut second = match plan.passes() {
        tr::RecoveryPasses::Once => tr::PassEvidence::NOT_REQUIRED,
        tr::RecoveryPasses::Twice(_) => pass,
    };
    let decide = |first, second, effects| tr::decide_recovery(&plan, tr::RecoveryObservation {
        path: tr::PathEvidence::SearchStates, effects, first, second,
    });
    let effects = match meta.runtime {
        Some(runtime) if plan.evaluates_effects() => match runtime.recovery {
            Some(fx) if !fx.active() => tr::EffectEvidence::NoEffects,
            // continued violations need their effects before the search advances
            Some(fx) if mode == CheckMode::Bfs || !runtime.one_worker => {
                if let Some(verified) = crate::rt::recover(|| {
                    replay::<P>(&plan, p, overflow, fx, t, &mut pass, &mut second)
                        .filter(|d| d.outcome().settled() && !d.outcome().exits_run())
                }) { return verified; }
                tr::EffectEvidence::NotReplayed
            }
            None if !runtime.one_worker && !runtime.prints && !crate::rt::init_prints() => tr::EffectEvidence::NoEffects,
            _ => tr::EffectEvidence::NotReplayed,
        },
        _ => tr::EffectEvidence::NoEffects,
    };
    decide(pass, second, effects)
}

/// Replay only TLC's walks, from the registers the previous walk left behind
fn replay<P: Spec>(plan: &tr::RecoveryPlan, p: &Path<P::St>, overflow: Option<OverflowAction>, fx: crate::rt::RecoveryEffects, t: TraceArgs, first: &mut tr::PassEvidence, second: &mut tr::PassEvidence) -> Option<tr::DecidedRecovery> {
    use tr::RecoveryVisibility::TlcVisibleEffects;
    let cap = t.max_set_size;
    let visible = |phase| plan.effects(phase) == Some(TlcVisibleEffects);
    let prefix = p.fingerprint_steps().len();
    let walk = |pass: &mut tr::PassEvidence, counterexample: Option<tr::CounterexampleRecovery>| {
        if (counterexample.is_some() || visible(RecoveryPhase::PrefixRecovery)) && !fx.recover_init() {
            return false;
        }
        if fx.through.is_empty() { return true; }
        for (i, (&slot, pair)) in p.slots.iter().zip(p.states.windows(2)).enumerate() {
            let phase = match (i + 1).cmp(&prefix) {
                std::cmp::Ordering::Less => RecoveryPhase::PrefixRecovery,
                std::cmp::Ordering::Equal => RecoveryPhase::LastStateRecovery,
                std::cmp::Ordering::Greater => RecoveryPhase::FinalActionRebuild,
            };
            if counterexample.is_none() && !visible(phase) { continue; }
            if phase == RecoveryPhase::FinalActionRebuild
                && let StepEvidence::FailsLikeTlc(kind) = pass.final_step
            {
                // the sink cannot attribute pruned copies to an action or identify the
                // precise cap crossing, and mutable registers can move the fault
                if !matches!(kind, RecoveryFailureKind::EvalFault(_)) || P::meta().pruned_checks
                    || crate::generated::writes_registers::<P>() { return false; }
                let mut sink = DiagnosticPass::new(Membership::WorkerPrefix);
                return fx.recover_action(slot, i as u64 + 1, || {
                    P::successors(&pair[0], false, &mut sink);
                }) && sink.end == DiagnosticEnd::Raised;
            }
            // a check or an earlier recovery step can change the registers and hence
            // the faults and counts of this action, even after a matching successor
            if crate::generated::writes_registers::<P>() {
                let evidence = crate::rt::at_level(i as u64 + 1, || action_fits::<P>(&pair[0], &ExpandFrom::now::<P>(), slot, cap));
                if evidence != StepEvidence::Clean {
                    match phase {
                        RecoveryPhase::PrefixRecovery => pass.prefix = evidence,
                        RecoveryPhase::LastStateRecovery => pass.last_state = evidence,
                        RecoveryPhase::FinalActionRebuild => pass.final_step = evidence,
                        RecoveryPhase::EnginePathRebuild | RecoveryPhase::Formatting => unreachable!(),
                    }
                    return false;
                }
            }
            let mut matched = None;
            if !fx.recover_action(slot, i as u64 + 1, || {
                P::traced_successors(&pair[0], &mut |k, t| {
                    let same = t.as_ref() == pair[1].as_ref();
                    if matched.is_none() && (same || (phase.matches_by_fingerprint() && P::fp(t) == P::fp(&pair[1]))) {
                        matched = Some((P::meta().action_key(k), same));
                    }
                });
            }) { return false; }
            let action = P::meta().action_key(slot);
            if matched != Some((action, true)) {
                if phase == RecoveryPhase::FinalActionRebuild && matched.is_none()
                    && pass.final_step == StepEvidence::Clean
                    && P::meta().tlc_action_ids.last().is_some_and(|&id| action == crate::generated::ActionKey::Index(id))
                    && !P::meta().pruned_checks && !P::meta().view && !P::meta().symmetry {
                    pass.final_step = StepEvidence::FailsLikeTlc(plan.exhausted_actions(phase));
                    return true;
                }
                return false;
            }
        }
        // even a pruned tail is rebuilt for the postcondition counterexample
        if visible(RecoveryPhase::FinalActionRebuild) {
            if let Some(PrunedEnd::Successor { slot, it, reads }) = &p.pruned {
                // the pruned state has no encoding to compare. The same parent, slot,
                // cursor and register inputs determine its values even if Init wrote
                // different registers from those present at the stop
                let Some(last) = p.states.last() else { return false; };
                if pass.final_step != StepEvidence::Clean { return false; }
                if crate::generated::writes_registers::<P>() {
                    pass.final_step = crate::rt::at_level(p.states.len() as u64, || action_fits::<P>(last, &ExpandFrom::now::<P>(), *slot, cap));
                    if pass.final_step != StepEvidence::Clean { return false; }
                }
                let mut matched = false;
                return fx.recover_action(*slot, p.states.len() as u64, || {
                    P::traced_pruned(last, &mut |k, _, cursor| {
                        if k == *slot && cursor == it && crate::rt::ExpansionReads::current() == *reads {
                            matched = true;
                        }
                    });
                }) && matched;
            }
            if let Some(OverflowAction::Slot { slot, .. }) = overflow && let Some(last) = p.states.last() {
                if pass.final_step != StepEvidence::Clean || crate::generated::writes_registers::<P>() { return false; }
                return fx.recover_action(slot, p.states.len() as u64, || {
                    P::traced_successors(last, &mut |_, _| {});
                });
            }
        }
        true
    };
    if !walk(first, None) { return None; }
    if matches!(plan.passes(), tr::RecoveryPasses::Twice(_)) && !walk(second, None) { return None; }
    let decided = tr::decide_recovery(plan, tr::RecoveryObservation {
        path: tr::PathEvidence::SearchStates, effects: tr::EffectEvidence::ReplayedAsTlc,
        first: *first, second: *second,
    });
    let observed = tr::WorkerObservers::from_sources(t.counterexample, P::meta().runtime.is_some_and(|r| r.prints) || crate::rt::init_prints());
    let Some(kind) = decided.counterexample(p.pruned.is_some(), observed) else { return Some(decided); };
    // the worker starts afresh; a null from the printer is not a failed build
    let mut worker = *first;
    if worker.final_step == StepEvidence::FailsLikeTlc(RecoveryFailureKind::NullSuccessor) {
        worker.final_step = StepEvidence::Clean;
    }
    if !walk(&mut worker, Some(kind)) { return None; }
    decided.with_worker(worker)
}

/// Whether the verified behavior has a printable representation
#[derive(Debug)]
pub enum RenderOutcome<T = Rendered> {
    /// The complete trace
    Rendered(T),
    /// A pruned value has no printable representation
    Unprintable(Unprintable),
}

impl RenderOutcome {
    /// Omit an unavailable display without discarding the search result
    pub(crate) fn display(self) -> Option<Rendered> {
        match self {
            Self::Rendered(r) => Some(r),
            Self::Unprintable(e) => {
                eprintln!("no counterexample trace: {e}");
                None
            }
        }
    }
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

/// How TLC recovers `to` from `from` by its fingerprint, which the sink reads from Next in
/// the order TLC generates the successors
fn recover<P: Spec>(from: &P::St, to: &P::St, reached: Reached) -> Recover {
    struct Step<P: Spec> {
        want: P::Fp,
        generated: u64,
        kept_before: u64,
        matched: bool,
        pruned_before: bool,
        failed: bool,
        _model: std::marker::PhantomData<P>,
    }
    impl<P: Spec> GenSink<P::St> for Step<P> {

        fn generated(&mut self) {
            self.generated += 1;
        }

        fn emit(&mut self, t: &P::St) {
            if self.matched {
                return;
            }
            if P::fp(t) == self.want {
                self.matched = true;
                // every successor before this one that Next did not emit was pruned
                self.pruned_before = self.generated - 1 > self.kept_before;
            } else {
                self.kept_before += 1;
            }
        }

        fn overflow(&mut self) {
            // TLC generates the whole action, so a failure after the match fails it too
            self.failed = true;
        }

        fn pruned(&mut self, _: u32) {}
    }
    let mut step = Step::<P> { want: P::fp(to), generated: 0, kept_before: 0, matched: false, pruned_before: false, failed: false, _model: std::marker::PhantomData };
    P::successors(from, false, &mut step);
    let fingerprints_pruned = P::meta().view || P::meta().symmetry;
    let generated = if P::meta().tlc_action_ids.is_empty() || !P::meta().labels_each_copy || reached.kept > step.generated {
        step.generated
    } else {
        // pruned successors carry no slot, so conservatively charge all of them to the largest action
        reached.largest.saturating_add(step.generated - reached.kept)
    };
    Recover { generated, found: step.matched && !(fingerprints_pruned && step.pruned_before), failed: step.failed }
}

impl<St> Path<St> {
    /// The states the trace shows, the pruned one it ends in included
    pub(crate) fn len(&self) -> usize {
        self.states.len() + usize::from(self.pruned.is_some())
    }

    /// The steps TLC's breadth-first search recovers by fingerprint as it prints the trace
    /// (`TLCTrace.printTrace`): each to the state whose expansion stopped it. The step to a
    /// failing successor after it TLC finds by the successor itself
    pub(crate) fn fingerprint_steps(&self) -> &[Recover] {
        match (&self.pruned, self.target) {
            // an atom's error, as a deadlock, is raised expanding the last state, which TLC
            // recovers by its fingerprint too
            (Some(_), _) | (None, Target::Deadlock | Target::Overflow | Target::Atom(_)) => {
                &self.recover
            }
            (None, Target::Invariant(_) | Target::KeptInvariant(_) | Target::PrunedInvariant(_) | Target::Property(..)) => {
                &self.recover[..self.recover.len().saturating_sub(1)]
            }
        }
    }
}

/// When the host can skip invariant checks or stop collecting later successors in a batch
/// because no open goal reads kept codes or a single invariant goal is already satisfied
#[derive(Clone, Copy)]
enum StopPolicy {
    /// General search (multiple goals, deadlock, or overflow); `check_kept` is false when no
    /// goal inspects kept-state invariant codes
    General { check_kept: bool },
    /// Single invariant-failure search (`first_inv_event` or single-target `reconstruct`):
    /// once a guaranteed-unseen kept failure (chunk 0 / sequential only) or pruned failure is
    /// met, later siblings skip `invariants_hold`, and once buffered successors in the batch
    /// pass `limit` (or immediately when `None`) no more successors need to be collected
    SingleInv {
        code: Option<u32>,
        kept: bool,
        /// Only chunk 0 (and single-worker sequential expansion) has an exact `seen ∪ here`
        /// view of earlier states in the batch; later parallel chunks must not let a kept-state
        /// hit suppress checks or drop siblings in case an earlier chunk already emitted its fp
        kept_stops: bool,
        pruned: bool,
        limit: Option<usize>,
    },
}

impl StopPolicy {
    fn for_targets(targets: &[Target], checks: PrunedChecks, limit: u64) -> Self {
        if let [target] = targets
            && let Some((code, kept, pruned)) = target.inv_filter()
        {
            return Self::SingleInv {
                code: Some(code),
                kept,
                kept_stops: true,
                pruned: pruned && checks == PrunedChecks::Checked,
                limit: Some(usize::try_from(limit).unwrap_or(usize::MAX)),
            };
        }
        Self::General { check_kept: targets.iter().any(|t| t.inv_filter().is_some_and(|(_, k, _)| k)) }
    }

    fn for_chunk(self, chunk: usize) -> Self {
        match self {
            Self::SingleInv { code, kept, pruned, limit, .. } => Self::SingleInv {
                code,
                kept,
                kept_stops: chunk == 0,
                pruned,
                limit,
            },
            other => other,
        }
    }

    fn check_kept(self, hit: bool) -> bool {
        match self {
            Self::General { check_kept } => check_kept,
            Self::SingleInv { kept, .. } => kept && !hit,
        }
    }

    fn matches_kept(self, code: u32) -> bool {
        match self {
            Self::General { .. } => false,
            Self::SingleInv { kept: true, kept_stops: true, code: want, .. } => code != 0 && want.is_none_or(|w| code == w),
            Self::SingleInv { .. } => false,
        }
    }

    fn matches_pruned(self, code: u32) -> bool {
        match self {
            Self::General { .. } => false,
            Self::SingleInv { pruned: true, code: Some(want), .. } => code == want,
            Self::SingleInv { pruned: true, code: None, .. } => {
                code != 0 && crate::generated::PrunedFail::parse(code).invariant_code() != 0
            }
            Self::SingleInv { pruned: false, .. } => false,
        }
    }

    fn can_stop_collecting(self, buffered_in_batch: usize) -> bool {
        match self {
            Self::General { .. } => false,
            Self::SingleInv { limit, .. } => limit.is_none_or(|l| buffered_in_batch > l),
        }
    }
}

/// What Next emits from the states of one batch, for the shared search: each successor the
/// search has not seen, with its invariant code checked as Next emits it, the pruned
/// successors that fail a check with how many kept successors came before each, and the
/// first states with no successor or with one outside the encoding
struct Collect<'a, P: Spec> {
    seen: &'a (dyn Seen + Sync),
    /// The keys this batch already checked, so a successor met twice is checked once
    here: FpSet<P::Fp>,
    out: Expansion,
    /// The index in the batch of the state being expanded, and the successors it returned
    parent: u32,
    kept: u32,
    overflowed: bool,
    stop: StopPolicy,
    /// True once a failing successor satisfied `StopPolicy::SingleInv`
    hit: bool,
    /// True once `hit` is set and no further successors are needed to decide the path limit
    done_collecting: bool,
}

impl<'a, P: Spec> Collect<'a, P> {
    fn new(seen: &'a (dyn Seen + Sync), stop: StopPolicy) -> Self {
        Self {
            seen,
            here: FpSet::default(),
            out: Expansion::default(),
            parent: 0,
            kept: 0,
            overflowed: false,
            stop,
            hit: false,
            done_collecting: false,
        }
    }

    /// Expands `s`, the state at index `i` of the batch
    fn expand(&mut self, i: usize, s: &P::St) {
        self.parent = i as u32;
        self.kept = 0;
        self.overflowed = false;
        let dead = P::successors(s, false, self) == 0 && P::meta().check_deadlock;
        if dead {
            self.out.dead.get_or_insert(i);
        }
        // a sequence a pruned successor cuts short leaves the encoding too
        let truncated = self.out.pruned.iter().rev().take_while(|p| p.parent == self.parent).any(|p| p.code == warpspec_abi::PRUNED_TRUNCATED);
        if self.overflowed || truncated {
            // the model names no slot here; the path's last step names it again
            self.out.over.get_or_insert((i, warpspec_abi::NO_SLOT, None));
        }
    }
}

impl<P: Spec> GenSink<P::St> for Collect<'_, P> {
    fn generated(&mut self) {}

    fn emit(&mut self, t: &P::St) {
        if self.done_collecting {
            return;
        }
        let fp = P::fp(t);
        let key = key_of(fp);
        if self.seen.contains(key) {
            return;
        }
        // the search checks a state only once, where it first meets it, as TLC does;
        // earlier-level keys are skipped above, while same-level duplicates stay in `kids`
        // so the buffered limit counts them identically across thread counts and backends
        let fresh = !self.seen.in_level(key) && self.here.insert(fp);
        let code = if fresh && self.stop.check_kept(self.hit) { P::invariants_hold(t) } else { 0 };
        self.out.kids.words.extend_from_slice(&t.as_ref()[..P::W]);
        self.out.kids.fingerprints.push(key);
        self.out.kids.codes.push(code);
        self.out.parents.push(self.parent);
        self.out.slots.push(warpspec_abi::NO_SLOT);
        self.kept = self.kept.saturating_add(1);
        if self.stop.matches_kept(code) {
            self.hit = true;
        }
        if self.hit && self.stop.can_stop_collecting(self.out.kids.len()) {
            self.done_collecting = true;
        }
    }

    fn overflow(&mut self) {
        self.overflowed = true;
    }

    fn pruned(&mut self, code: u32) {
        if self.done_collecting {
            return;
        }
        if code != 0 {
            self.out.pruned.push(PrunedKid { parent: self.parent, slot: warpspec_abi::NO_SLOT, code, after_kids: self.kept, it: Vec::new() });
            if self.stop.matches_pruned(code) {
                self.hit = true;
                if self.stop.can_stop_collecting(self.out.kids.len()) {
                    self.done_collecting = true;
                }
            }
        }
    }
}

/// A key as the shared search holds it: the 64-bit fingerprint, or all 128 bits of a wide one
fn key_of<K: FpKey>(k: K) -> u128 {
    let mut w = [0u64; 2];
    k.put(&mut w[..K::WORDS]);
    u128::from(w[0]) | (u128::from(w[1]) << 64)
}

/// States of one batch are expanded in chunks of this many, one chunk per worker
const CHUNK: usize = 1024;

/// The host's successor function for the shared search ([`warpspec_trace::Expand`]): Next
/// run on the CPU, on `threads` workers, or for a model that writes TLC's registers on one,
/// in the search's order, with the registers each state was expanded with kept for naming
/// the slots of a path through it
struct HostExpand<P: Spec> {
    threads: usize,
    /// Whether the model writes registers, so states are expanded one at a time in order
    in_order: bool,
    /// Whether initial states have their invariants checked: not where Init's failures were
    /// settled before the search
    init_checks: bool,
    /// Whether only the frontier's registers are kept
    frontier: bool,
    /// Early-stop policy for single first-failure searches
    stop: StopPolicy,
    /// Each kept initial state's invariant failures, in the cfg's order
    init_failures: Vec<Vec<u32>>,
    init_at: Vec<u32>,
    /// The registers each state was expanded with, by key, where `in_order`
    regs: FpMap<P::Fp, BTreeMap<i64, i64>>,
}

impl<P: Spec> HostExpand<P> {
    fn new(threads: usize, init_checks: bool, frontier: bool, stop: StopPolicy) -> Self {
        Self {
            threads: threads.max(1),
            in_order: P::meta().runtime.is_some_and(|r| r.one_worker),
            init_checks,
            frontier,
            stop,
            init_failures: Vec::new(),
            init_at: Vec::new(),
            regs: FpMap::default(),
        }
    }

    /// The registers the search expanded `s` with, where the model writes them
    fn regs_of(&self, s: &P::St) -> Option<&BTreeMap<i64, i64>> {
        self.regs.get(&P::fp(s))
    }
}

impl<P: Spec> Expand for HostExpand<P> {
    type Error = std::convert::Infallible;

    fn check_deadlock(&self) -> bool {
        P::meta().check_deadlock
    }

    fn words(&self) -> usize {
        P::W
    }

    fn max_run(&self) -> usize {
        // one state at a time keeps the registers each state reads the search's
        if self.in_order { 1 } else { CHUNK.saturating_mul(self.threads) }
    }

    fn init_pruned(&self) -> &[u32] {
        P::meta().init_pruned
    }

    fn init_at(&self) -> &[u32] {
        &self.init_at
    }

    fn init_failures(&self, i: usize) -> Option<&[u32]> {
        self.init_failures.get(i).map(Vec::as_slice)
    }

    fn level(&mut self, depth: usize) {
        // TLCGet("level") evaluates as the search did: at each level's depth, on every worker
        crate::rt::set_level(depth as u64 + 1);
        if self.frontier {
            self.regs.clear();
        }
    }

    fn drop_paths(&mut self) {
        self.frontier = true;
        self.regs.clear();
        if let StopPolicy::SingleInv { limit, .. } = &mut self.stop {
            *limit = None;
        }
    }

    fn init(&mut self) -> Result<States, Self::Error> {
        let mut states = States::default();
        let mut seen = FpSet::default();
        let mut pruned_at = Vec::new();
        self.init_failures.clear();
        self.init_at.clear();
        for (at, item) in crate::init_order::replay::<P>(CheckMode::Bfs) {
            match item {
                crate::init_order::Item::Kept(k) => {
                    let s = &P::init()[k];
                    let fp = P::fp(s);
                    // a state Init repeats is checked once, where the search first meets it
                    if seen.insert(fp) {
                        // an initial state ends a trace for each invariant it fails, as
                        // `--continue` notes every one there
                        let mut failures = Vec::new();
                        if self.init_checks {
                            P::invariant_failures(s, &mut |code| failures.push(code));
                        }
                        states.words.extend_from_slice(&s.as_ref()[..P::W]);
                        states.fingerprints.push(key_of(fp));
                        states.codes.push(failures.first().copied().unwrap_or(0));
                        self.init_failures.push(failures);
                        self.init_at.push(at);
                    }
                }
                crate::init_order::Item::Pruned(j) => pruned_at.push((j, at)),
            }
        }
        pruned_at.sort_by_key(|&(j, _)| j);
        self.init_at.extend(pruned_at.into_iter().map(|(_, at)| at));
        crate::rt::start_rest();
        Ok(states)
    }

    fn expand(&mut self, states: &[u64]) -> Result<Expansion, Self::Error> {
        struct Nothing;
        impl Seen for Nothing {
            fn contains(&self, _: u128) -> bool {
                false
            }
            fn in_level(&self, _: u128) -> bool {
                false
            }
        }
        self.expand_unseen(states, &Nothing)
    }

    fn expand_unseen(&mut self, states: &[u64], seen: &(dyn Seen + Sync)) -> Result<Expansion, Self::Error> {
        let w = P::W.max(1);
        let n = states.len() / w;
        if self.in_order {
            let mut c = Collect::<P>::new(seen, self.stop);
            let mut done = 0;
            for (i, words) in states.chunks_exact(w).enumerate() {
                let s = P::load(words);
                self.regs.insert(P::fp(&s), crate::rt::snapshot());
                c.expand(i, &s);
                done = i + 1;
                if c.done_collecting {
                    break;
                }
            }
            c.out.done = done;
            return Ok(c.out);
        }
        let chunks = n.div_ceil(CHUNK);
        let idx = AtomicUsize::new(0);
        let stop_at = AtomicUsize::new(usize::MAX);
        let stop = self.stop;
        let work = || {
            let mut mine = Vec::new();
            loop {
                let k = idx.fetch_add(1, Ordering::Relaxed);
                if k >= chunks || k >= stop_at.load(Ordering::Acquire) {
                    break;
                }
                let mut c = Collect::<P>::new(seen, stop.for_chunk(k));
                let mut last = k * CHUNK;
                for (i, words) in states.chunks_exact(w).enumerate().skip(k * CHUNK).take(CHUNK) {
                    c.expand(i, &P::load(words));
                    last = i + 1;
                    if c.done_collecting {
                        stop_at.fetch_min(k + 1, Ordering::AcqRel);
                        break;
                    }
                }
                mine.push((k, last, c.done_collecting, c.out));
            }
            mine
        };
        // a narrow batch, or one worker, runs here: a deep chain of levels would otherwise
        // start a thread for each
        let workers = self.threads.clamp(1, chunks.max(1));
        let mut outs: Vec<(usize, usize, bool, Expansion)> = if workers == 1 {
            work()
        } else {
            std::thread::scope(|sc| {
                let handles: Vec<_> = (0..workers).map(|_| sc.spawn(work)).collect();
                handles.into_iter().flat_map(|h| h.join().expect("trace worker panicked")).collect()
            })
        };
        outs.sort_by_key(|(k, ..)| *k);
        // the chunks' parents already index the whole batch, so they join in order; stop at
        // the earliest chunk that settled the search so later chunks' dropped parents never leak
        let mut all = Expansion::default();
        for (_, last, stopped, o) in outs {
            all.done = last;
            all.dead = all.dead.or(o.dead);
            all.over = all.over.or(o.over);
            all.pruned.extend(o.pruned);
            all.kids.words.extend(o.kids.words);
            all.kids.fingerprints.extend(o.kids.fingerprints);
            all.kids.codes.extend(o.kids.codes);
            all.parents.extend(o.parents);
            all.slots.extend(o.slots);
            if stopped {
                break;
            }
        }
        Ok(all)
    }
}

/// The goal a target asks the shared search for, `test` its code's predicate; a target only
/// rendered, never searched for, admits no state
fn goal_of<'a>(target: Target, checks: PrunedChecks, test: &'a dyn Fn(u32) -> bool) -> Goal<'a> {
    match (target, target.inv_filter()) {
        (Target::Deadlock, _) => Goal::Deadlock,
        (Target::Overflow, _) => Goal::Overflow,
        (_, Some((_, kept, pruned))) => Goal::Invariant {
            kept: kept.then_some(test),
            pruned: (pruned && checks == PrunedChecks::Checked).then_some(test),
        },
        (_, None) => Goal::Invariant { kept: None, pruned: None },
    }
}

/// Why the trace search stopped before it found a target
pub(crate) use warpspec_trace::Missed as SearchFailure;

/// The host path the shared search reached for `target`, each step's slot named under the
/// registers the search expanded its state with; an error where the search kept no path
fn host_path<P: Spec>(x: &HostExpand<P>, target: Target, r: SearchReached, limit: u64) -> Result<Path<P::St>> {
    let place = r.last.as_ref().map(|l| l.place);
    let Some(found) = r.path else {
        return Err(eyre!(SearchFailure::Limit(limit)));
    };
    if let SharedEnd::Pruned(SharedPruned::Init(j)) = found.end {
        return Ok(pruned_init(target, j));
    }
    let states: Vec<P::St> = found.states.iter().map(|w| P::load(w)).collect();
    let regs: Vec<Option<BTreeMap<i64, i64>>> = states.iter().map(|s| x.regs_of(s).cloned()).collect();
    let writes = crate::generated::writes_registers::<P>();
    let path = path_through_with::<P>(target, states, place, writes, |j| {
        if let Some(Some(r)) = regs.get(j) {
            crate::rt::restore(r);
        }
    })?;
    match (found.end, r.code) {
        (SharedEnd::Pruned(SharedPruned::Successor { .. }), Some(code)) => ends_pruned::<P>(path, code),
        (SharedEnd::Pruned(SharedPruned::Successor { .. }), None) => Err(eyre!("a pruned successor the search met with no code")),
        (SharedEnd::Last | SharedEnd::Overflow(..), _) => Ok(path),
        (SharedEnd::Pruned(SharedPruned::Init(_)), _) => unreachable!("handled above"),
    }
}

/// Finds a shortest path to a state that fails as `target` says, keeping at most `limit`
/// states, and buffering at most `limit` successors of a level, on `threads` workers.
/// A state failing the reported invariant ends the path even when another invariant fails
/// at the same depth: the run may have stopped on it before it saw the rest of its level
pub fn reconstruct<P: Spec>(target: Target, checks: PrunedChecks, threads: usize, limit: u64) -> Result<Path<P::St>> {
    reconstruct_all::<P>(&[target], checks, threads, limit).pop().expect("one path per target")
}

/// `reconstruct` for each of `targets` in one search of `warpspec_trace`'s, which runs to the
/// depth of the deepest; a path per target, in order, or why that target has none
pub fn reconstruct_all<P: Spec>(targets: &[Target], checks: PrunedChecks, threads: usize, limit: u64) -> Vec<Result<Path<P::St>>> {
    // no progress report shows the stopped search as running while its trace is built
    crate::progress::pause();
    crate::rt::set_thread_level(None);
    crate::rt::set_level(0);
    let codes: Vec<u32> = targets.iter().map(|t| t.inv_filter().map_or(0, |(c, _, _)| c)).collect();
    let tests: Vec<Box<dyn Fn(u32) -> bool>> = codes.iter().map(|&c| Box::new(move |code| code == c) as Box<dyn Fn(u32) -> bool>).collect();
    let goals: Vec<Goal<'_>> = targets.iter().zip(&tests).map(|(&t, test)| goal_of(t, checks, &**test)).collect();
    let mut x = HostExpand::<P>::new(threads, true, false, StopPolicy::for_targets(targets, checks, limit));
    let found = match reconstruct_goals(&mut x, &goals, Keep::Paths(limit)) {
        Ok(found) => found,
        Err(e) => {
            let why = e.to_string();
            return targets.iter().map(|_| Err(eyre!("{why}"))).collect();
        }
    };
    targets
        .iter()
        .zip(found)
        .map(|(&target, r)| match r {
            Ok(r) => host_path::<P>(&x, target, r, limit),
            Err(why) => Err(eyre!(why)),
        })
        .collect()
}

/// How the first state the search reaches with a successor that overflows or fails to
/// evaluate fails, found as `reconstruct` finds it but keeping only the level it expands, so a
/// run that prints no trace, or whose trace passes `--trace-limit`, still tells a false Assert
/// and another evaluation error from an overflow; None when the model does not say which
/// slot failed, or the search never reaches such a state
pub fn overflow_fault<P: Spec>(threads: usize, checks: PrunedChecks) -> Option<Failed> {
    overflow_stop::<P>(threads, checks, false).0
}

/// Like [`overflow_fault`], and when `deadlock` is true also reports whether expanding that
/// failing state failed before Next generated any successor (kept or pruned), which causes TLC
/// to check that state for a deadlock and run its POSTCONDITIONs
pub fn overflow_stop<P: Spec>(threads: usize, checks: PrunedChecks, deadlock: bool) -> (Option<Failed>, bool) {
    crate::rt::set_thread_level(None);
    crate::rt::set_level(0);
    let mut x = HostExpand::<P>::new(threads, false, true, StopPolicy::General { check_kept: false });
    let reached = match reconstruct_goals(&mut x, &[Goal::Overflow], Keep::Frontier) {
        Ok(mut found) => found.pop().and_then(Result::ok),
        // the host expands on the CPU and never fails, so only a contradiction of its own lands here
        Err(e) => panic!("the host's expansion contradicts the shared trace search: {e}"),
    };
    let Some(SearchReached { last: Some(last), .. }) = reached else {
        return (None, false);
    };
    let s = P::load(&last.state);
    // the slot that fails reads the registers the search expanded the state with
    if let Some(r) = x.regs_of(&s) {
        crate::rt::restore(r);
    }
    let then_deadlocked = deadlock && raised_before_any_successor::<P>(&s, last.depth + 1);
    crate::rt::expand_begin();
    let fault = P::overflow_action(&s, checks).and_then(|a| a.failed());
    (fault, then_deadlocked)
}

/// Whether the run a trace explains checked the states CONSTRAINT or ACTION_CONSTRAINT prunes
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PrunedChecks {
    /// It checked them as TLC does, so its failure may be on one
    Checked,
    /// It never did (a GPU build without `--cfg warpspec_gpu_pruned_checks`), so its failure
    /// is on a kept state, even where a pruned one fails first
    Unchecked,
}

impl PrunedChecks {
    /// The GPU kernels': they check pruned states only when built with
    /// `--cfg warpspec_gpu_pruned_checks`, with the PTX built the same way
    pub const GPU: Self = if cfg!(warpspec_gpu_pruned_checks) { Self::Checked } else { Self::Unchecked };
}


/// The first state, in TLC's order, that fails any invariant, found frontier-only
#[derive(Debug)]
pub(crate) enum FirstInv<St> {
    /// An initial state, kept or pruned, fails with this code
    Initial(u32),
    /// A successor the search keeps fails with this code
    Kept(u32),
    /// A successor of `parent` that CONSTRAINT or ACTION_CONSTRAINT prunes fails with `code`
    /// at 1-based TLC `level`
    Pruned { code: u32, parent: St, level: u64 },
}

impl<St> FirstInv<St> {
    pub(crate) fn code(&self) -> u32 {
        match *self {
            Self::Initial(c) | Self::Kept(c) | Self::Pruned { code: c, .. } => c,
        }
    }
}

/// The first failure [`first_inv_event`] found, with the path to it where the caller asked
/// for one
#[derive(Debug)]
pub(crate) struct Settled<St> {
    pub(crate) first: FirstInv<St>,
    /// The path to `first`: None where none was asked for or `first` is an initial state,
    /// which `reconstruct` reaches without exploring, and an error once the levels passed the
    /// trace limit
    pub(crate) path: Option<Result<Path<St>>>,
}


/// The first state, kept or pruned, that fails any invariant in TLC's breadth-first emission
/// order, whatever its code, found by `warpspec_trace`'s search. A search's level reports the
/// lowest code it saw, while TLC stops at the first failing state it meets: a pruned
/// successor that raises an error in a later invariant before a kept one violates an earlier
/// invariant stops TLC on the error. Without `trace_limit` only the frontier is kept, so a run
/// without a trace settles it too. With it, the levels are kept for the path to the failure,
/// under `reconstruct`'s limits, so no third search finds that path; once they pass the limit
/// only the frontier is, and the failure is still settled. None when no state fails
pub(crate) fn first_inv_event<P: Spec>(checks: PrunedChecks, threads: usize, trace_limit: Option<u64>) -> Result<Option<Settled<P::St>>> {
    crate::rt::set_thread_level(None);
    crate::rt::set_level(0);
    let any_pruned = |c: u32| c != 0 && crate::generated::PrunedFail::parse(c).invariant_code() != 0;
    let wants = |c: u32| checks == PrunedChecks::Checked && any_pruned(c);
    if let Some(code) = crate::generated::first_init_failure::<P>(wants) {
        return Ok(Some(Settled { first: FirstInv::Initial(code), path: None }));
    }
    let kept = |c: u32| c != 0;
    let goal = Goal::Invariant { kept: Some(&kept), pruned: (checks == PrunedChecks::Checked).then_some(&any_pruned as &dyn Fn(u32) -> bool) };
    let keep = match trace_limit {
        Some(limit) => Keep::Settle(limit),
        None => Keep::Frontier,
    };
    // Init's failures are settled above, so its states are not checked a second time
    let stop = StopPolicy::SingleInv {
        code: None,
        kept: true,
        kept_stops: true,
        pruned: checks == PrunedChecks::Checked,
        limit: trace_limit.map(|l| usize::try_from(l).unwrap_or(usize::MAX)),
    };
    let mut x = HostExpand::<P>::new(threads, false, trace_limit.is_none(), stop);
    let reached = match reconstruct_goals(&mut x, &[goal], keep) {
        Ok(mut found) => found.pop().expect("one result per goal"),
        Err(e) => bail!("{e}"),
    };
    let r = match reached {
        Ok(r) => r,
        Err(SearchFailure::Unreached(_)) => return Ok(None),
        Err(SearchFailure::Limit(limit)) => bail!("the first failure's search passed a limit of {limit} states it never sets"),
    };
    let (Some(code), Some(last)) = (r.code, r.last.clone()) else {
        bail!("the first failure's search ended at no failing state");
    };
    let limit = trace_limit.unwrap_or(u64::MAX);
    match r.end {
        SharedEnd::Pruned(SharedPruned::Successor { .. }) => {
            let path = trace_limit.map(|_| host_path::<P>(&x, Target::PrunedInvariant(code), r, limit));
            Ok(Some(Settled { first: FirstInv::Pruned { code, parent: P::load(&last.state), level: last.depth as u64 + 2 }, path }))
        }
        SharedEnd::Last => {
            let path = trace_limit.map(|_| host_path::<P>(&x, Target::KeptInvariant(code), r, limit));
            Ok(Some(Settled { first: FirstInv::Kept(code), path }))
        }
        SharedEnd::Pruned(SharedPruned::Init(_)) | SharedEnd::Overflow(..) => bail!("the first failure's search ended past Init's settled failures"),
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


/// The path through `states`, each a successor of the one before, ending in a state that fails
/// as `target` says, with the slot of each step and the last state's place `end` in its level
pub fn path_through<P: Spec>(target: Target, states: Vec<P::St>, end: Option<usize>) -> Result<Path<P::St>> {
    path_through_with::<P>(target, states, end, false, |_| {})
}

/// `path_through` for a walk that saved `regs[j]`, the registers as state `j`'s expansion
/// started, for each state it expanded: each step is named under the registers the walk read
/// there, and the registers are left as the last state's expansion started
pub fn path_through_regs<P: Spec>(target: Target, states: Vec<P::St>, regs: &[BTreeMap<i64, i64>]) -> Result<Path<P::St>> {
    if regs.is_empty() {
        return path_through::<P>(target, states, None);
    }
    path_through_with::<P>(target, states, None, true, |j| {
        if let Some(r) = regs.get(j) {
            crate::rt::restore(r);
        }
    })
}

/// `path_through`, calling `before(j)` before naming the slot that leaves state `j`; with
/// `writes`, `before` puts the registers back as the search had them at state `j`, and the
/// slots write them as they are named
fn path_through_with<P: Spec>(target: Target, states: Vec<P::St>, end: Option<usize>, writes: bool, mut before: impl FnMut(usize)) -> Result<Path<P::St>> {
    crate::progress::pause();
    let mut slots = Vec::with_capacity(states.len().saturating_sub(1));
    let mut recovers = Vec::with_capacity(states.len().saturating_sub(1));
    // naming a step's slot evaluates Next again, which prints nothing a second time; with the
    // registers put back for each step, a slot reads what a sibling before it wrote, as in the
    // search
    let was = crate::rt::mute(if writes { crate::rt::Mute::Prints } else { crate::rt::Mute::All });
    crate::rt::set_thread_level(None);
    let named = states.windows(2).enumerate().try_for_each(|(j, w)| {
        crate::rt::set_level(j as u64 + 1);
        before(j);
        crate::rt::expand_begin();
        let (k, reached) = slot_between::<P>(&w[0], &w[1]).ok_or_else(|| eyre!("no slot builds trace state {} from state {}", j + 2, j + 1))?;
        slots.push(k);
        before(j);
        crate::rt::expand_begin();
        recovers.push(recover::<P>(&w[0], &w[1], reached));
        Ok::<(), color_eyre::Report>(())
    });
    // the last state is expanded again to name an action that fails from it, under the
    // registers the search expanded it with
    if let (Ok(()), Some(last)) = (&named, states.len().checked_sub(1)) {
        before(last);
    }
    crate::rt::mute(was);
    named?;

    let expansion = if matches!(target, Target::Overflow) { ExpandFrom::now::<P>() } else { ExpandFrom::default() };
    Ok(Path { expansion, target, states, slots, end, pruned: None, recover: recovers })
}

/// Selects the same failing copy for stop placement and trace rendering
pub(crate) fn first_pruned<P: Spec, T>(from: &P::St, code: u32, select: impl Fn(u32, &[u64]) -> T) -> Option<T> {
    let mut found = None;
    P::traced_pruned(from, &mut |slot, c, cursor| {
        if found.is_none() && c == code {
            found = Some(select(slot, cursor));
        }
    });
    found
}

/// `path` extended past its last state to the first pruned successor that fails with `code`
pub fn ends_pruned<P: Spec>(mut path: Path<P::St>, code: u32) -> Result<Path<P::St>> {
    let last = path.states.last().ok_or_else(|| eyre!("a pruned successor with no state before it"))?;
    // Next runs again from the registers `path_to` left as the search expanded `last` with,
    // printing nothing a second time and leaving them as they were
    let regs = crate::rt::snapshot();
    let writes = crate::generated::writes_registers::<P>();
    let was = crate::rt::mute(if writes { crate::rt::Mute::Prints } else { crate::rt::Mute::All });
    // the saved expansion records this level, which a stale thread level would replace
    crate::rt::set_thread_level(None);
    crate::rt::set_level(path.states.len() as u64);
    crate::rt::expand_begin();
    let found = first_pruned::<P, _>(last, code, PrunedEnd::successor);
    crate::rt::mute(was);
    crate::rt::restore(&regs);
    path.pruned = Some(found.ok_or_else(|| eyre!("no slot builds the pruned successor of trace state {}", path.states.len()))?);
    Ok(path)
}

/// The path to the initial state at index `j` of `SpecMeta::init_pruned`, which fails as `target` says
pub fn pruned_init<St>(target: Target, j: usize) -> Path<St> {
    Path {
        target,
        states: Vec::new(),
        slots: Vec::new(),
        end: None,
        pruned: Some(PrunedEnd::Init(j)),
        expansion: ExpandFrom::default(),
        recover: Vec::new(),
    }
}

/// The slots of one expansion of a state, as a second expansion names them
pub(crate) struct ExpansionSlots<St> {
    /// Each successor the constraints keep, with the slot that built it, in the order
    /// `successors` emits them and as many times
    pub kept: Vec<(u32, St)>,
    /// The slot and failure code of each pruned successor that fails a check TLC still makes
    /// on it, in the order `successors` reports them
    pub pruned: Vec<(u32, u32)>,
    /// The action that overflows first, kept and pruned successors alike
    pub overflow: Option<OverflowAction>,
}

/// The slots of the expansion of `s`, a state at TLC `level`, which the search just ran. None
/// for a model that writes TLC's registers, whose second expansion would read them as the
/// first left them
pub(crate) fn expansion_slots<P: Spec>(s: &P::St, level: u64) -> Option<ExpansionSlots<P::St>> {
    if crate::generated::writes_registers::<P>() {
        return None;
    }
    let was = crate::rt::mute(crate::rt::Mute::All);
    crate::rt::set_thread_level(None);
    crate::rt::set_level(level);
    let mut kept = Vec::new();
    crate::rt::expand_begin();
    P::traced_successors(s, &mut |k, t| kept.push((k, *t)));
    let mut pruned = Vec::new();
    crate::rt::expand_begin();
    P::traced_pruned(s, &mut |k, c, _| pruned.push((k, c)));
    crate::rt::expand_begin();
    let overflow = P::overflow_action(s, PrunedChecks::Checked);
    crate::rt::mute(was);
    Some(ExpansionSlots { kept, pruned, overflow })
}

/// Total kept successors and largest action count through the action that built the target
#[derive(Default)]
struct Reached {
    kept: u64,
    largest: u64,
}

/// The first slot that builds `to` and how many copies each reached action can contribute
fn slot_between<P: Spec>(from: &P::St, to: &P::St) -> Option<(u32, Reached)> {
    let mut slot = None;
    let mut reached = Reached::default();
    let mut previous = None;
    let mut count = 0u64;
    P::traced_successors(from, &mut |k, t| {
        reached.kept = reached.kept.saturating_add(1);
        let action = P::meta().action_key(k);
        if previous != Some(action) {
            if slot.is_some() { return; }
            previous = Some(action);
            count = 0;
        }
        count = count.saturating_add(1);
        reached.largest = reached.largest.max(count);
        if slot.is_none() && t.as_ref() == to.as_ref() { slot = Some(k); }
    });
    slot.map(|k| (k, reached))
}

/// The first slot whose successor of `from` has fingerprint `fp`, and that successor
fn successor_with<P: Spec>(from: &P::St, fp: P::Fp) -> Option<(u32, P::St)> {
    let mut found = None;
    P::traced_successors(from, &mut |k, t| {
        if found.is_none() && P::fp(t) == fp {
            found = Some((k, *t));
        }
    });
    found
}

/// The step of a lasso from the state shown before it, `from`, to graph state `to`, and the
/// state it shows. Under VIEW the graph has a node per view, standing for every state with
/// it, so as TLC does the lasso goes from each state shown to the first successor in `to`'s
/// view, which may not be `to` itself
fn lasso_step<P: Spec>(from: &P::St, to: &P::St) -> Option<(u32, P::St)> {
    if P::meta().view {
        successor_with::<P>(from, P::fp(to))
    } else {
        slot_between::<P>(from, to).map(|(k, _)| (k, *to))
    }
}

/// Under VIEW, the first successor of `from` in `to`'s view, as TLC recovers a trace step
pub(crate) fn first_of_view_step<P: Spec>(from: &P::St, to: &P::St) -> Option<(u32, P::St)> {
    successor_with::<P>(from, P::fp(to))
}

/// Kept state `s` as TLC prints a state
pub(crate) fn state_text<P: Spec>(s: &P::St) -> Result<String> {
    Shown::Kept(s).text::<P>()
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

/// The action that overflows from `last`, the `n`th state of a behavior, expanded again at
/// its level as the search expanded it
fn overflow_from<P: Spec>(last: &P::St, n: usize, checks: PrunedChecks) -> Option<OverflowAction> {
    overflow_and_successor::<P>(last, n, checks, false).0
}

/// The action that overflows from a state, and the variables of the successor TLC's trace
/// ends at when one was asked for and the action raised its error on it
type OverflowSuccessor = (Option<OverflowAction>, Option<Result<RenderOutcome<Vec<Val>>>>);

/// [`overflow_from`], and with `successor`, for an error TLC raised in a CONSTRAINT or
/// ACTION_CONSTRAINT check on a successor Next built, that successor's variables, decoded under
/// the same registers
fn overflow_and_successor<P: Spec>(last: &P::St, n: usize, checks: PrunedChecks, successor: bool) -> OverflowSuccessor {
    // naming the action expands the last state again, which prints nothing a second time,
    // from the registers the search expanded it with; a slot reads what a sibling before it
    // wrote, as in the search, so its Assert fails as it did there, and the registers are
    // left as they were
    let regs = crate::rt::snapshot();
    let writes = crate::generated::writes_registers::<P>();
    let was = crate::rt::mute(if writes { crate::rt::Mute::Prints } else { crate::rt::Mute::All });
    crate::rt::set_thread_level(None);
    crate::rt::set_level(n as u64);
    crate::rt::expand_begin();
    let action = P::overflow_action(last, checks);
    let raised_in_pruning = matches!(action, Some(OverflowAction::Slot { fault: Fault::Assert | Fault::Eval | Fault::Module | Fault::Undefined | Fault::Unknown, stage, .. }) if stage.is_pruning());
    let vals = (successor && raised_in_pruning).then(|| {
        let mut values = Vec::new();
        for (i, &var) in P::meta().var_names.iter().enumerate() {
            crate::rt::restore(&regs);
            crate::rt::expand_begin();
            match P::decode_overflow_var(last, checks, i) {
                Ok(value) => values.push(value),
                Err(e) if e.is::<MissingValue>() => return Ok(RenderOutcome::Unprintable(Unprintable { var })),
                Err(e) => return Err(e.wrap_err(format!("cannot decode the successor's {var}"))),
            }
        }
        Ok(RenderOutcome::Rendered(values))
    });
    crate::rt::mute(was);
    crate::rt::restore(&regs);
    (action, vals)
}

/// Whether expanding `last`, the `n`th state of a behavior, failed a build before Next
/// generated any successor of it, kept or pruned. TLC then checks the state for a deadlock
/// too (`Worker.run` compares `statesGenerated` once `doNextFailed` returns), which without
/// `-continue` prints nothing more but runs the POSTCONDITIONs. Expanded again from the
/// registers the search expanded it with, as [`overflow_and_successor`] does
pub fn raised_before_any_successor<P: Spec>(last: &P::St, n: usize) -> bool {
    /// Counts the successors generated up to the first failed build, as TLC counts them
    #[derive(Default)]
    struct FirstBuild {
        generated: u64,
        building: bool,
        raised_first: Option<bool>,
    }
    impl<St> crate::generated::GenSink<St> for FirstBuild {
        fn generated(&mut self) {
            if self.raised_first.is_none() {
                self.generated += 1;
                self.building = true;
            }
        }
        fn emit(&mut self, _: &St) {
            self.building = false;
        }
        fn overflow(&mut self) {
            // a failed build undoes its own count
            if self.raised_first.is_none() {
                self.raised_first = Some(self.generated == u64::from(self.building));
            }
        }
        fn pruned(&mut self, _: u32) {
            self.building = false;
        }
    }
    crate::progress::pause();
    let regs = crate::rt::snapshot();
    let writes = crate::generated::writes_registers::<P>();
    let was = crate::rt::mute(if writes { crate::rt::Mute::Prints } else { crate::rt::Mute::All });
    crate::rt::set_thread_level(None);
    crate::rt::set_level(n as u64);
    crate::rt::expand_begin();
    let mut sink = FirstBuild::default();
    P::successors(last, false, &mut sink);
    crate::rt::mute(was);
    crate::rt::restore(&regs);
    sink.raised_first.unwrap_or(false)
}

/// How the successor of the last of `states` failed, for a behavior that stopped on an
/// overflow and printed no trace naming it
pub fn behavior_fault<P: Spec>(states: &[P::St], checks: PrunedChecks) -> Option<Failed> {
    crate::progress::pause();
    overflow_from::<P>(states.last()?, states.len(), checks)?.failed()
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
                    if raised_class.is_some() || st.is_pruning() {
                        stage = Some(st);
                    }
                    let head = match (fault, st) {
                        (Fault::Overflow, _) => format!("Error: Encoding overflow computing a successor of state {n} with action {a}"),
                        // TLC's words, without the message, which the model does not keep
                        (Fault::Assert, Stage::Next) => format!("Error: The first argument of Assert evaluated to FALSE computing a successor of state {n} with action {a}"),
                        (Fault::Eval | Fault::Module | Fault::Undefined | Fault::Unknown, Stage::Next) => format!("Error: Evaluating action {a} failed computing a successor of state {n}"),
                        (Fault::Assert, Stage::Constraint) => format!("Error: The first argument of Assert evaluated to FALSE evaluating the CONSTRAINT on the successor of state {n} that action {a} built"),
                        (Fault::Eval | Fault::Module | Fault::Undefined | Fault::Unknown, Stage::Constraint) => format!("Error: Evaluating the CONSTRAINT failed on the successor of state {n} that action {a} built"),
                        (Fault::Assert, Stage::ActionConstraint) => format!("Error: The first argument of Assert evaluated to FALSE evaluating the ACTION_CONSTRAINT on the successor of state {n} that action {a} built"),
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
        stage: stage.map(|s| warpspec_abi::FaultStage::of_code(s.flag())),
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
    /// What the cycle's last step reaches
    pub back: Back,
}

/// The state a lasso's cycle closes on
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Back {
    /// Its first state
    First,
    /// A state with its first state's fingerprint: under SYMMETRY, one of its orbit, which TLC
    /// still prints as going back to it
    Orbit,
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

        Ok(Self { stem, cycle, back: Back::First })
    }

    /// The behavior this lasso of graph states stands for, when the graph keeps one state per
    /// orbit, so consecutive states need not be steps of Next. As TLC rebuilds its trace, each
    /// state after the initial one becomes the first successor of the state before it with its
    /// fingerprint, and the cycle closes on a state of its first state's orbit
    pub fn behavior<P: Spec<St = St>>(&self) -> Result<Self>
    where
        St: Copy,
    {
        let all: Vec<St> = self.stem.iter().chain(&self.cycle).copied().collect();
        let mut out = Vec::with_capacity(all.len());
        let mut cur = all[0];
        out.push(cur);
        for (i, next) in all.iter().enumerate().skip(1) {
            let (_, t) = successor_with::<P>(&cur, P::fp(next)).ok_or_else(|| eyre!("no successor of lasso state {i} has the fingerprint of state {}", i + 1))?;
            cur = t;
            out.push(cur);
        }

        let cycle = out.split_off(self.stem.len());
        Ok(Self { stem: out, cycle, back: Back::Orbit })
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
/// the next view, never substituting another state of the view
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
    let back = match lasso.back {
        // the closing step only returns to the first state's view, as TLC's `Back to state`
        Back::First => lasso_step::<P>(&shown_states[last - 1], &lasso.cycle[0]).map(|(k, _)| k),
        Back::Orbit => successor_with::<P>(&shown_states[last - 1], P::fp(&lasso.cycle[0])).map(|(k, _)| k),
    };
    let back_to = match (lasso.cycle.len(), back) {
        (1, _) => {
            text.push_str(&format!("State {}: Stuttering\n", last + 1));
            json!({"state": last, "action": "Stuttering"})
        }
        (_, None) => bail!("no slot builds lasso state {first} from state {last}"),
        (_, Some(k)) => {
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

// the tests run the trace fixtures, which only a non-sweep build in the repository lists
#[cfg(all(test, warpspec_repo_models))]
pub(crate) mod tests {
    use std::collections::BTreeMap;

    use super::*;
    use crate::generated::{pruned_kept_trace, pruned_unshown, trace_deadinv, trace_deadlock, trace_diehard, trace_hanoi, trace_invdepths, trace_mcdieharder, trace_missionaries, trace_overflow, trace_pruned, trace_pruned_init, trace_rich, trace_samelevel, trace_twoinv, trace_values, trace_wideseq};

    /// One state of a TLC counterexample: the action into it and each variable's value
    #[derive(Debug)]
    pub(crate) struct TlcState {
        pub action: String,
        pub vars: BTreeMap<String, String>,
    }

    /// How a TLC liveness counterexample closes its cycle
    #[derive(Debug, PartialEq, Eq)]
    pub(crate) enum TlcLoop {
        /// `Back to state N: <A>`
        Back(usize, String),
        /// `State N: Stuttering`, the last state repeating forever
        Stuttering,
    }

    /// The text of the TLC log `log` under results/tlc
    fn tlc_log(log: &str) -> String {
        let path = format!("{}/../../results/tlc/{log}", env!("CARGO_MANIFEST_DIR"));
        std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{path}: {e}"))
    }

    /// The counterexample a single-worker TLC log prints
    fn tlc_trace(log: &str) -> Vec<TlcState> {
        tlc_states(&tlc_log(log)).0
    }

    /// The liveness counterexample a single-worker TLC log prints, with how its cycle closes
    pub(crate) fn tlc_lasso(log: &str) -> (Vec<TlcState>, TlcLoop) {
        let (states, back) = tlc_states(&tlc_log(log));
        (states, back.expect("a TLC liveness counterexample closes its cycle"))
    }

    /// The operator an action header names: TLC 1.8 and later add a split action's constant
    /// arguments (`Acquire(Q)`), which TLC 1.7 and a trace's `action` leave off
    fn bare(header: &str) -> String {
        op_name(header).to_string()
    }

    /// The states of a TLC counterexample, and the line that closes a liveness one's cycle
    fn tlc_states(text: &str) -> (Vec<TlcState>, Option<TlcLoop>) {
        let mut out: Vec<TlcState> = Vec::new();
        let mut last: Option<String> = None;
        let mut on = false;
        let mut back = None;
        for line in text.lines() {
            if line.starts_with("Error: The behavior up to this point is:") || line.starts_with("Error: The following behavior constitutes a counter-example:") {
                on = true;
                continue;
            }

            if !on {
                continue;
            }

            // an error in Next follows its trace with where TLC was evaluating
            if line.starts_with(|c: char| c.is_ascii_digit()) || line.starts_with("Finished") || line.starts_with("Error:") {
                break;
            }

            if let Some(rest) = line.strip_prefix("Back to state ") {
                let (n, a) = rest.split_once(": <").unwrap();
                back = Some(TlcLoop::Back(n.parse().unwrap(), bare(a.split(" line ").next().unwrap().trim_end_matches('>'))));
                break;
            }

            if line.starts_with("State ") && line.ends_with(": Stuttering") {
                back = Some(TlcLoop::Stuttering);
                break;
            }

            if let Some(rest) = line.strip_prefix("State ") {
                let inner = rest.split_once('<').unwrap().1.trim_end_matches('>');
                let action = bare(inner.split(" line ").next().unwrap());
                out.push(TlcState { action, vars: BTreeMap::new() });
                last = None;
            } else if line.trim().is_empty() {
                last = None;
            } else if let Some((name, value)) = line.trim_start_matches("/\\ ").split_once(" = ")
                && (line.starts_with("/\\ ") || last.is_none())
            {
                out.last_mut().unwrap().vars.insert(name.to_string(), value.to_string());
                last = Some(name.to_string());
            } else {
                // TLC wraps a long value onto more lines
                let name = last.clone().expect("a value line before any variable");
                let v = out.last_mut().unwrap().vars.get_mut(&name).unwrap();
                v.push(' ');
                v.push_str(line.trim());
            }
        }

        (out, back)
    }

    /// TLA+ value text with set members, record fields and function pairs sorted, so two
    /// printings of one value compare equal whatever order each chose
    pub(crate) fn canon(text: &str) -> String {
        fn list(t: &[char], i: &mut usize, close: &str, sep: &str) -> Vec<String> {
            let mut xs = Vec::new();
            loop {
                skip(t, i);
                if at(t, *i, close) {
                    *i += close.len();
                    return xs;
                }

                xs.push(value(t, i));
                skip(t, i);
                if at(t, *i, sep) {
                    *i += sep.len();
                }
            }
        }

        fn skip(t: &[char], i: &mut usize) {
            while *i < t.len() && t[*i].is_whitespace() {
                *i += 1;
            }
        }

        fn at(t: &[char], i: usize, s: &str) -> bool {
            s.chars().enumerate().all(|(k, c)| t.get(i + k) == Some(&c))
        }

        fn value(t: &[char], i: &mut usize) -> String {
            skip(t, i);
            if at(t, *i, "<<") {
                *i += 2;
                return format!("<<{}>>", list(t, i, ">>", ",").join(", "));
            }

            match t[*i] {
                '{' => {
                    *i += 1;
                    let mut xs = list(t, i, "}", ",");
                    xs.sort();
                    format!("{{{}}}", xs.join(", "))
                }
                '[' => {
                    *i += 1;
                    let mut xs = list(t, i, "]", ",");
                    xs.sort();
                    format!("[{}]", xs.join(", "))
                }
                '(' => {
                    *i += 1;
                    let mut xs = list(t, i, ")", "@@");
                    xs.sort();
                    format!("({})", xs.join(" @@ "))
                }
                _ => {
                    let start = *i;
                    if t[*i] == '"' {
                        // past the closing quote, which no backslash escapes
                        *i += 1;
                        while t[*i] != '"' {
                            *i += if t[*i] == '\\' { 2 } else { 1 };
                        }

                        *i += 1;
                    } else {
                        while *i < t.len() && (t[*i].is_alphanumeric() || t[*i] == '_' || t[*i] == '-') {
                            *i += 1;
                        }
                    }

                    let atom: String = t[start..*i].iter().collect();
                    // a record field or a function pair carries its value along
                    skip(t, i);
                    for arrow in ["|->", ":>"] {
                        if at(t, *i, arrow) {
                            *i += arrow.len();
                            return format!("{atom} {arrow} {}", value(t, i));
                        }
                    }

                    atom
                }
            }
        }

        let t: Vec<char> = text.chars().collect();
        let mut i = 0;
        value(&t, &mut i)
    }

    /// What a fixture's run stops on
    enum Want {
        Invariant(&'static str),
        Deadlock,
        Overflow,
    }

    /// Every successor Next emits from a state, and whether one left the encoding
    struct Kids<St> {
        kids: Vec<St>,
        overflowed: bool,
    }

    impl<St: Copy> GenSink<St> for Kids<St> {
        fn generated(&mut self) {}

        fn emit(&mut self, s: &St) {
            self.kids.push(*s);
        }

        fn overflow(&mut self) {
            self.overflowed = true;
        }

        fn pruned(&mut self, _: u32) {}
    }

    fn successors_of<P: Spec>(s: &P::St) -> (u32, Vec<P::St>) {
        let mut c = Kids { kids: Vec::new(), overflowed: false };
        let n = P::successors(s, false, &mut c);
        (n, c.kids)
    }

    fn fails<P: Spec>(s: &P::St, target: Target) -> bool {
        match target {
            Target::Invariant(_) | Target::KeptInvariant(_) | Target::PrunedInvariant(_) => P::invariants_hold(s) != 0,
            Target::Deadlock => successors_of::<P>(s).0 == 0,
            Target::Overflow => {
                let mut c = Kids { kids: Vec::new(), overflowed: false };
                P::successors(s, false, &mut c);
                c.overflowed
            }
            Target::Property(..) | Target::Atom(_) => unreachable!("no search looks for a property's state"),
        }
    }

    /// The least depth of a failing state, from a plain BFS that keeps no parents
    fn failing_depth<P: Spec>(target: Target) -> usize {
        let mut seen = HashSet::new();
        let mut level: Vec<P::St> = P::init().iter().copied().filter(|s| seen.insert(P::fp(s))).collect();
        for d in 0.. {
            assert!(!level.is_empty(), "no failing state");
            if level.iter().any(|s| fails::<P>(s, target)) {
                return d;
            }

            level = level.iter().flat_map(|s| successors_of::<P>(s).1).filter(|t| seen.insert(P::fp(t))).collect();
        }

        unreachable!()
    }

    /// How many distinct states a BFS reaches up to and including the first failing depth
    fn failing_states<P: Spec>(target: Target) -> usize {
        let mut seen = HashSet::new();
        let mut level: Vec<P::St> = P::init().iter().copied().filter(|s| seen.insert(P::fp(s))).collect();
        while !level.iter().any(|s| fails::<P>(s, target)) {
            level = level.iter().flat_map(|s| successors_of::<P>(s).1).filter(|t| seen.insert(P::fp(t))).collect();
        }

        seen.len()
    }

    /// Reconstructs the fixture's trace and checks it step by step against the model and
    /// against TLC's counterexample in `log`; `same` when that is the only shortest path TLC's
    /// order and ours can pick, so the states must match too
    fn check<P: Spec>(want: Want, log: &str, same: bool) -> Path<P::St> {
        let target = match want {
            Want::Invariant(n) => Target::Invariant(1 + P::meta().invariant_names.iter().position(|x| *x == n).unwrap() as u32),
            Want::Deadlock => Target::Deadlock,
            Want::Overflow => Target::Overflow,
        };
        let path = reconstruct::<P>(target, PrunedChecks::Checked, 1, 1 << 20).unwrap();
        // the trace does not depend on how many threads search
        let par = reconstruct::<P>(target, PrunedChecks::Checked, 4, 1 << 20).unwrap();
        assert_eq!(path.slots, par.slots);
        assert!(path.states.iter().zip(&par.states).all(|(a, b)| a.as_ref() == b.as_ref()));
        assert_eq!(path.states.len(), path.slots.len() + 1);

        // (a) it starts in Init
        assert!(P::init().iter().any(|s| s.as_ref() == path.states[0].as_ref()));
        // (b) each step is a successor Next emits, built by the slot named for it
        for (i, w) in path.states.windows(2).enumerate() {
            assert!(successors_of::<P>(&w[0]).1.iter().any(|t| t.as_ref() == w[1].as_ref()), "step {} is no successor", i + 1);
            let mut built = false;
            P::traced_successors(&w[0], &mut |k, t| built |= k == path.slots[i] && t.as_ref() == w[1].as_ref());
            assert!(built, "slot {} does not build step {}", path.slots[i], i + 1);
        }

        // (c) only the last state fails, as the run reported
        let (last, rest) = path.states.split_last().unwrap();
        assert!(rest.iter().all(|s| !fails::<P>(s, target)));
        match target {
            Target::Invariant(code) | Target::KeptInvariant(code) | Target::PrunedInvariant(code) => assert_eq!(P::invariants_hold(last), code),
            Target::Deadlock => assert_eq!(successors_of::<P>(last).0, 0),
            Target::Overflow => assert!(fails::<P>(last, target)),
            Target::Property(..) | Target::Atom(_) => unreachable!("no search looks for a property's state"),
        }

        // (d) it is as long as the BFS depth of the first failure
        assert_eq!(path.states.len() - 1, failing_depth::<P>(target));

        // TLC's counterexample has the same length, actions and values
        let tlc = tlc_trace(log);
        assert_eq!(tlc.len(), path.states.len(), "TLC's trace length");
        for (i, (s, t)) in path.states.iter().zip(&tlc).enumerate() {
            let action = if i == 0 { "Initial predicate" } else { op_name(P::meta().slot_names[path.slots[i - 1] as usize]) };
            assert_eq!(action, t.action, "state {}", i + 1);
            assert_eq!(t.vars.len(), P::meta().var_names.len());
            if !same {
                continue;
            }

            for (j, name) in P::meta().var_names.iter().enumerate() {
                let mut ours = String::new();
                P::fmt_var(s, j, &mut ours).unwrap();
                assert_eq!(canon(&ours), canon(&t.vars[*name]), "state {} variable {name}", i + 1);
            }
        }

        let inv = match want {
            Want::Invariant(n) => Some(InvFailure::Violated(P::meta().invariant_names.iter().find(|x| **x == n).unwrap())),
            Want::Deadlock | Want::Overflow => None,
        };
        let r = render::<P>(&path, inv, PrunedChecks::Checked).unwrap().display().unwrap();
        assert_eq!(r.json["trace"].as_array().unwrap().len(), path.states.len());
        assert!(r.text.contains(&format!("State {}: <", path.states.len())));
        path
    }

    #[test]
    fn diehard() {
        let _runtime = crate::rt::test_support::runtime_alone();
        let p = check::<trace_diehard::Params>(Want::Invariant("NotSolved"), "examples/diehard_diehard-w1.log", true);
        assert_eq!(p.states.len(), 7);
        let r = render::<trace_diehard::Params>(&p, Some(InvFailure::Violated("NotSolved")), PrunedChecks::Checked).unwrap().display().unwrap();
        assert!(r.text.starts_with(
            "Error: Invariant NotSolved is violated.\nError: The behavior up to this point is:\nState 1: <Initial predicate>\n/\\ big = 0\n/\\ small = 0\n\nState 2: <FillBigJug>\n/\\ big = 5\n"
        ));
        assert!(r.text.ends_with("State 7: <BigToSmall>\n/\\ big = 4\n/\\ small = 3\n\n"));
        assert_eq!(r.json["trace"][6]["vars"], json!({"big": 4, "small": 3}));
        assert_eq!(r.json["violation"], json!({"kind": "invariant", "name": "NotSolved"}));
    }

    #[test]
    fn mcdieharder() {
        let _runtime = crate::rt::test_support::runtime_alone();
        check::<trace_mcdieharder::Params>(Want::Invariant("NotSolved"), "examples/diehard_mcdieharder-w1.log", true);
    }

    #[test]
    fn missionaries() {
        let _runtime = crate::rt::test_support::runtime_alone();
        // TLC walks SUBSET of the bank in another order, so it finds another crossing of the
        // same length
        let p = check::<trace_missionaries::Params>(Want::Invariant("Solution"), "examples/missionariesandcannibals_missionariesandcannibals-w1.log", false);
        assert_eq!(p.states.len(), 12);
    }

    #[test]
    fn hanoi() {
        let _runtime = crate::rt::test_support::runtime_alone();
        let p = check::<trace_hanoi::Params>(Want::Invariant("NotSolved"), "examples/tower_of_hanoi_hanoi_toolbox_model_1_mc-w1.log", true);
        // 31 moves for 5 disks
        assert_eq!(p.states.len(), 32);
    }

    #[test]
    fn deadlock() {
        let _runtime = crate::rt::test_support::runtime_alone();
        let p = check::<trace_deadlock::Params>(Want::Deadlock, "regress/trace_deadlock-w1.log", true);
        let r = render::<trace_deadlock::Params>(&p, None, PrunedChecks::Checked).unwrap().display().unwrap();
        assert!(r.text.starts_with("Error: Deadlock reached.\nError: The behavior up to this point is:\n"));
        assert_eq!(r.json["violation"], json!({"kind": "deadlock", "name": null}));
        assert_eq!(r.json["trace"][2]["action"], json!("Acquire"));
        assert_eq!(r.json["trace"][2]["call"], json!("Acquire(Q)"));
        assert_eq!(r.json["trace"][2]["vars"]["owner"], json!({"a": "P", "b": "Q"}));
    }

    #[test]
    fn rich_multiword() {
        let _runtime = crate::rt::test_support::runtime_alone();
        type P = trace_rich::Params;
        const { assert!(trace_rich::W > 1) };
        let p = check::<P>(Want::Invariant("Safe"), "regress/trace_rich-w1.log", true);
        let last = p.states.last().unwrap();
        let var = |n: &str| P::decode_var(last, P::meta().var_names.iter().position(|x| *x == n).unwrap()).unwrap().to_json();
        assert_eq!(var("msgs"), json!([{"from": "p1", "val": 0}, {"from": "p2", "val": 1}]));
        assert_eq!(var("trail"), json!([{"n": 0, "who": "p1"}, {"n": 0, "who": "p2"}]));
        assert_eq!(var("hist"), json!({"p1": [0, 7], "p2": [1, 7], "p3": []}));
        assert_eq!(var("pair"), json!([0, "x"]));
        assert_eq!(var("info"), json!({"count": 2, "last": "p2", "ok": true}));
        assert_eq!(var("queue"), json!(["p1", "p2", "p3"]));
        assert_eq!(var("seen"), json!([true, false]));
        let mut text = String::new();
        P::fmt_var(last, P::meta().var_names.iter().position(|x| *x == "trail").unwrap(), &mut text).unwrap();
        // TLC prints `who` first, the field it interned first (regress/trace_rich-w1.log)
        assert_eq!(text, "<<[who |-> p1, n |-> 0], [who |-> p2, n |-> 0]>>");
    }

    #[test]
    fn sequences_past_two_words_print_as_tlc() {
        let _runtime = crate::rt::test_support::runtime_alone();
        type P = trace_wideseq::Params;
        const { assert!(trace_wideseq::W >= 4) };
        let p = check::<P>(Want::Invariant("Bad"), "regress/trace_wideseq-w1.log", true);
        let last = p.states.last().unwrap();
        let s = P::meta().var_names.iter().position(|x| *x == "s").unwrap();
        let want: Vec<i64> = (4..=19).map(|i| 50 * i).collect();
        assert_eq!(P::decode_var(last, s).unwrap().to_json(), json!(want));
        let mut text = String::new();
        P::fmt_var(last, s, &mut text).unwrap();
        let items: Vec<String> = want.iter().map(i64::to_string).collect();
        assert_eq!(text, format!("<<{}>>", items.join(", ")));
    }

    #[test]
    fn canon_sorts() {
        let _runtime = crate::rt::test_support::runtime_alone();
        assert_eq!(canon("{m1, c1}"), canon("{c1,  m1}"));
        assert_eq!(canon("[E |-> {m1, c2}, W |-> {}]"), canon("[W |-> {}, E |-> {c2, m1}]"));
        assert_ne!(canon("<<1, 2>>"), canon("<<2, 1>>"));
        assert_eq!(canon(r#"("ok" :> "a\"," @@ "node-1" :> 0)"#), r#"("node-1" :> 0 @@ "ok" :> "a\",")"#);
    }

    #[test]
    fn values_print_as_tlc() {
        let _runtime = crate::rt::test_support::runtime_alone();
        type P = trace_values::Params;
        const { assert!(trace_values::W > 1) };
        let p = check::<P>(Want::Invariant("Inv"), "regress/trace_values-w1.log", true);
        let last = p.states.last().unwrap();
        let ix = |n: &str| P::meta().var_names.iter().position(|x| *x == n).unwrap();
        let text = |n: &str| {
            let mut t = String::new();
            P::fmt_var(last, ix(n), &mut t).unwrap();
            t
        };
        assert_eq!(text("str"), r#""say \"hi\"\n\\""#);
        assert_eq!(text("fn"), r#"("node-1" :> 0 @@ "ok" :> 0)"#);
        assert_eq!(text("sub"), "{{}, {a}}");
        assert_eq!(text("big"), "{1, 70}");
        let var = |n: &str| P::decode_var(last, ix(n)).unwrap().to_json();
        assert_eq!(var("str"), json!("say \"hi\"\n\\"));
        assert_eq!(var("fn"), json!({"node-1": 0, "ok": 0}));
        assert_eq!(var("sub"), json!([[], ["a"]]));
        assert_eq!(var("big"), json!([1, 70]));
    }

    /// `Val::write_tla` over `decode_var` writes what the model's own `fmt_var` writes, on
    /// the first few thousand states a breadth-first search of the model reaches
    fn text_matches_model<P: Spec>() {
        let mut seen = HashSet::new();
        let mut level: Vec<P::St> = P::init().to_vec();
        let mut checked = 0;
        while !level.is_empty() && checked < 5000 {
            let mut next = Vec::new();
            for s in &level {
                if !seen.insert(P::fp(s)) {
                    continue;
                }
                for i in 0..P::meta().var_names.len() {
                    let (mut want, mut got) = (String::new(), String::new());
                    P::fmt_var(s, i, &mut want).unwrap();
                    P::decode_var(s, i).unwrap().write_tla(&mut got);
                    assert_eq!(got, want, "{} variable {}", P::meta().name, P::meta().var_names[i]);
                }
                checked += 1;
                next.extend(successors_of::<P>(s).1);
            }
            level = next;
        }
        assert!(checked > 1, "{}: only {checked} states", P::meta().name);
    }

    #[test]
    fn val_text_matches_generated_text() {
        let _runtime = crate::rt::test_support::runtime_alone();
        text_matches_model::<trace_values::Params>();
        text_matches_model::<trace_rich::Params>();
        text_matches_model::<trace_hanoi::Params>();
        text_matches_model::<trace_wideseq::Params>();
    }

    #[test]
    fn json_keys_stay_apart() {
        let _runtime = crate::rt::test_support::runtime_alone();
        let f = Val::Fun(vec![(Val::Model("p"), Val::Int(1)), (Val::Str("p"), Val::Int(2))]);
        assert_eq!(f.to_json(), json!([["p", 1], ["p", 2]]));
        let g = Val::Fun(vec![(Val::Model("p"), Val::Int(1)), (Val::Model("q"), Val::Int(2))]);
        assert_eq!(g.to_json(), json!({"p": 1, "q": 2}));
    }

    #[test]
    fn trace_ends_in_pruned_successor() {
        let _runtime = crate::rt::test_support::runtime_alone();
        // TLC checks Inv on x = 4, which CONSTRAINT prunes, so its trace ends in a state the
        // search never keeps, printed from the slot's own values
        type P = trace_pruned::Params;
        let code = 1 + P::meta().invariant_names.iter().position(|x| *x == "Inv").unwrap() as u32;
        let path =
            reconstruct::<P>(Target::Invariant(code), PrunedChecks::Checked, 1, 1 << 20).unwrap();
        let par =
            reconstruct::<P>(Target::Invariant(code), PrunedChecks::Checked, 4, 1 << 20).unwrap();
        assert_eq!(path.slots, par.slots);
        assert_eq!(path.pruned, par.pruned);
        let Some(PrunedEnd::Successor { slot, .. }) = &path.pruned else {
            panic!(
                "the trace should end in a pruned successor, not {:?}",
                path.pruned
            );
        };
        assert_eq!(P::meta().slot_names[*slot as usize], "Up(2)");
        assert!(path.states.iter().all(|s| P::invariants_hold(s) == 0));

        let r = render::<P>(&path, Some(InvFailure::Violated("Inv")), PrunedChecks::Checked).unwrap().display().unwrap();
        let steps = r.json["trace"].as_array().unwrap();
        let tlc = tlc_trace("regress/trace_pruned-w1.log");
        assert_eq!(steps.len(), 3);
        assert_eq!(tlc.len(), steps.len());
        for (i, (step, t)) in steps.iter().zip(&tlc).enumerate() {
            assert_eq!(step["action"], t.action.as_str(), "state {}", i + 1);
            for name in P::meta().var_names {
                assert_eq!(
                    canon(step["tla"][*name].as_str().unwrap()),
                    canon(&t.vars[*name]),
                    "state {} variable {name}",
                    i + 1
                );
            }
        }
        assert_eq!(steps[2]["pruned"], true);
        assert_eq!(steps[2]["call"], "Up(2)");
        assert_eq!(steps[2]["vars"]["pair"], json!([2, 4]));
        assert_eq!(steps[2]["vars"]["r"], json!({"a": 4, "b": "hi"}));
        assert!(
            r.text.contains(
                "State 3: <Up>\n/\\ x = 4\n/\\ pair = {2, 4}\n/\\ r = [a |-> 4, b |-> \"hi\"]"
            ),
            "{}",
            r.text
        );
    }

    #[test]
    fn trace_of_pruned_initial_state() {
        let _runtime = crate::rt::test_support::runtime_alone();
        // TLC checks Low on x = 3, an initial state CONSTRAINT prunes
        type P = trace_pruned_init::Params;
        let path =
            reconstruct::<P>(Target::Invariant(1), PrunedChecks::Checked, 1, 1 << 20).unwrap();
        assert!(path.states.is_empty());
        assert_eq!(path.pruned, Some(PrunedEnd::Init(0)));
        let r = render::<P>(&path, Some(InvFailure::Violated("Low")), PrunedChecks::Checked).unwrap().display().unwrap();
        let log = std::fs::read_to_string(format!(
            "{}/../../results/tlc/regress/trace_pruned_init-w1.log",
            env!("CARGO_MANIFEST_DIR")
        ))
        .unwrap();
        assert!(log.contains("Error: Invariant Low is violated by the initial state:\nx = 3\n"));
        assert_eq!(
            r.text,
            "Error: Invariant Low is violated by the initial state:\nx = 3\n\n"
        );
        assert_eq!(r.json["trace"][0]["vars"]["x"], json!(3));
    }

    #[test]
    fn trace_ends_where_its_run_stopped() {
        let _runtime = crate::rt::test_support::runtime_alone();
        // Inv fails first on the pruned x = 3, which TLC reports, then on the kept x = 2, where
        // a GPU run that skips pruned states stops instead
        type P = pruned_kept_trace::Params;
        let x = |s: &<P as Spec>::St| match P::decode_var(s, 0).unwrap() {
            Val::Int(x) => x,
            v => panic!("x is not an integer: {v:?}"),
        };
        let checked =
            reconstruct::<P>(Target::Invariant(1), PrunedChecks::Checked, 2, 1 << 20).unwrap();
        assert_eq!(checked.states.iter().map(x).collect::<Vec<_>>(), [0]);
        let Some(PrunedEnd::Successor { slot, .. }) = checked.pruned else {
            panic!(
                "the checked run's trace should end in the pruned x = 3, not {:?}",
                checked.pruned
            );
        };
        assert_eq!(P::meta().slot_names[slot as usize], "Jump");
        let r = render::<P>(&checked, Some(InvFailure::Violated("Inv")), PrunedChecks::Checked).unwrap().display().unwrap();
        assert!(r.text.ends_with("State 2: <Jump>\nx = 3\n\n"), "{}", r.text);

        let unchecked =
            reconstruct::<P>(Target::Invariant(1), PrunedChecks::Unchecked, 2, 1 << 20).unwrap();
        assert_eq!(
            unchecked.states.iter().map(x).collect::<Vec<_>>(),
            [0, 1, 2]
        );
        assert_eq!(unchecked.pruned, None);
    }

    #[test]
    fn unprintable_pruned_value_costs_only_the_trace() {
        let _runtime = crate::rt::test_support::runtime_alone();
        // Inv fails on the pruned y = 2, whose vals is a set literal over x's 0..10000, which
        // the trace cannot print; the path is still found and the render says why it fails
        type P = pruned_unshown::Params;
        let code = 1 + P::meta().invariant_names.iter().position(|x| *x == "Inv").unwrap() as u32;
        let path =
            reconstruct::<P>(Target::Invariant(code), PrunedChecks::Checked, 1, 1 << 20).unwrap();
        assert_eq!(path.states.len(), 2);
        assert!(
            matches!(path.pruned, Some(PrunedEnd::Successor { .. })),
            "{:?}",
            path.pruned
        );
        let outcome = render::<P>(&path, Some(InvFailure::Violated("Inv")), PrunedChecks::Checked).unwrap();
        assert!(matches!(outcome, RenderOutcome::Unprintable(Unprintable { var: "vals" })));
    }

    #[test]
    fn trace_to_reported_invariant() {
        let _runtime = crate::rt::test_support::runtime_alone();
        // TLC stops at x = 1 and reports B, though A (the lower code) fails at the same depth
        type P = trace_twoinv::Params;
        let p = check::<P>(Want::Invariant("B"), "regress/trace_twoinv-w1.log", true);
        assert_eq!(p.states.len(), 2);
        let a = reconstruct::<P>(Target::Invariant(1), PrunedChecks::Checked, 1, 16).unwrap();
        let x = |path: &Path<<P as Spec>::St>| P::decode_var(&path.states[1], 0).unwrap();
        assert_eq!(x(&a), Val::Int(2));
        assert_eq!(x(&p), Val::Int(1));
    }

    #[test]
    fn one_search_traces_every_target() {
        let _runtime = crate::rt::test_support::runtime_alone();
        type P = trace_twoinv::Params;
        let both = reconstruct_all::<P>(&[Target::Invariant(2), Target::Invariant(1), Target::Deadlock], PrunedChecks::Checked, 2, 16);
        let x = |p: &Path<<P as Spec>::St>| P::decode_var(p.states.last().unwrap(), 0).unwrap();
        assert_eq!(x(both[0].as_ref().unwrap()), Val::Int(1));
        assert_eq!(x(both[1].as_ref().unwrap()), Val::Int(2));
        // TraceTwoInv never deadlocks, which leaves the others their paths
        let e = both[2].as_ref().unwrap_err().to_string();
        assert!(e.contains("without reaching the failure"), "{e}");
    }

    #[test]
    fn overflow_in_next_traces_to_the_state_and_names_the_action() {
        let _runtime = crate::rt::test_support::runtime_alone();
        // TLC stops on a division by zero computing a successor of x = 2, after Inc twice
        type P = trace_overflow::Params;
        let p = check::<P>(Want::Overflow, "regress/trace_overflow-w1.log", true);
        assert_eq!(p.states.len(), 3);
        let r = render::<P>(&p, None, PrunedChecks::Checked).unwrap().display().unwrap();
        assert!(r.text.starts_with("Error: Evaluating action Div failed computing a successor of state 3.\nError: The behavior up to this point is:\nState 1: <Initial predicate>\nx = 0\n"), "{}", r.text);
        assert!(r.text.ends_with("State 3: <Inc>\nx = 2\n\n"), "{}", r.text);
        assert_eq!(r.json["violation"], json!({"kind": "evaluation error", "name": "Div", "raised": "module", "site": 0, "stage": "next"}));
        assert_eq!(r.json["trace"][2]["vars"], json!({"x": 2}));
    }

    #[test]
    fn deadlock_outranks_a_deeper_invariant() {
        let _runtime = crate::rt::test_support::runtime_alone();
        // x = 1 deadlocks at depth 1 and x = 3 fails Inv at depth 2, both found expanding
        // depth 1; TLC expands x = 1 first, and the deadlock's trace is the shorter
        let p = check::<trace_deadinv::Params>(Want::Deadlock, "regress/dead_before_inv-w1.log", true);
        assert_eq!(p.states.len(), 2);
    }

    #[test]
    fn shallower_invariant_failure_ends_the_trace() {
        let _runtime = crate::rt::test_support::runtime_alone();
        // Inv1 (code 1) fails at depth 3 and Inv2 (code 2) at depth 1: the run stops at depth
        // 1 on Inv2, and the trace for its code ends there
        type P = trace_invdepths::Params;
        let p = check::<P>(Want::Invariant("Inv2"), "regress/trace_inv_depths-w1.log", true);
        assert_eq!(p.states.len(), 2);
        // a trace for Inv1 alone would run to depth 3, which the run never reaches
        assert_eq!(reconstruct::<P>(Target::Invariant(1), PrunedChecks::Checked, 2, 64).unwrap().states.len(), 4);
    }

    #[test]
    fn same_level_failure_across_workers() {
        let _runtime = crate::rt::test_support::runtime_alone();
        // level 60 spans two of the search's chunks; the invariant's trace goes through
        // a = 60 whatever the thread count
        let p = check::<trace_samelevel::Params>(Want::Invariant("Inv"), "regress/same_level-w1.log", true);
        assert_eq!(p.states.len(), 62);
    }

    #[test]
    fn trace_limit() {
        let _runtime = crate::rt::test_support::runtime_alone();
        // hiding the trace must not lower the default search capacity
        assert_eq!(recovery_limit::<trace_deadlock::Params>(1 << 26), 1 << 26);
        type P = trace_deadlock::Params;
        // the deadlock is at depth 2, and its trace needs no state past it
        let kept = |limit| {
            reconstruct::<P>(Target::Deadlock, PrunedChecks::Checked, 2, limit)
                .map(|p| p.states.len())
        };
        let through = failing_states::<P>(Target::Deadlock);
        assert_eq!(kept(through as u64).unwrap(), 3);
        let e = kept(1).unwrap_err();
        assert!(matches!(e.downcast_ref::<SearchFailure>(), Some(SearchFailure::Limit(1))), "{e}");

        // an invariant fails in the level that passes the limit, which yields no trace
        type D = trace_diehard::Params;
        // NotSolved, the second invariant
        let target = Target::Invariant(2);
        let through = failing_states::<D>(target) as u64;
        assert_eq!(reconstruct::<D>(target, PrunedChecks::Checked, 2, through).unwrap().states.len(), 7);
        let e = reconstruct::<D>(target, PrunedChecks::Checked, 2, through - 1).unwrap_err().to_string();
        assert!(e.contains("--trace-limit"), "{e}");
    }

    #[test]
    fn only_a_reached_fork_proves_the_action_exceeds_the_cap() {
        let _runtime = crate::rt::test_support::runtime_alone();
        let cap = u64::from(warpspec_abi::MULT_MAX);
        let fork = Some(warpspec_abi::FORK_SITE);
        assert!(Reach::Built.exceeds_cap(fork, cap));
        assert!(!Reach::Built.exceeds_cap(fork, cap + 1));
        assert!(!Reach::Built.exceeds_cap(None, cap));
        assert!(!Reach::Skipped.exceeds_cap(fork, cap));
        assert!(!Reach::Unknown.exceeds_cap(fork, cap));
    }

    /// A slot past the one a trace ends at is surely skipped only where both have names and
    /// they differ; `NO_SLOT`, which names no action, may be in the same one
    #[test]
    fn reach_skips_only_a_later_slot_of_another_name() {
        let _runtime = crate::rt::test_support::runtime_alone();
        let names = ["A", "A", "B"];
        assert_eq!(Reach::of(&names, 0, 1), Reach::Built);
        assert_eq!(Reach::of(&names, 1, 1), Reach::Built);
        assert_eq!(Reach::of(&names, 1, 0), Reach::Unknown);
        assert_eq!(Reach::of(&names, 2, 0), Reach::Skipped);
        assert_eq!(Reach::of(&names, warpspec_abi::NO_SLOT, 0), Reach::Unknown);
        assert_eq!(Reach::of(&names, 5, 2), Reach::Unknown);
    }

    #[test]
    fn first_inv_event_stops_checking_after_first_failure() {
        let _runtime = crate::rt::test_support::runtime_alone();
        use std::sync::atomic::AtomicU64;
        use crate::generated::{LiveMeta, ModelCode, SpecMeta};

        static INV_CHECKS: AtomicU64 = AtomicU64::new(0);
        struct WideFail;
        impl Spec for WideFail {
            const W: usize = 1;
            type St = [u64; 1];
            type Fp = u64;
            fn meta() -> &'static SpecMeta {
                static META: SpecMeta = SpecMeta {
                    name: "wide_fail",
                    code: ModelCode::Generated(b"wide_fail"),
                    check_deadlock: false,
                    symmetry: false,
                    init_generated: 1,
                    init_error: None,
                    view: false,
                    invariant_names: &["Inv"],
                    inv_one_code: false,
                    dense_key_bits: 0,
                    var_names: &["x"],
                    slot_names: &["Step"],
                    tlc_action_ids: &[],
                    init_pruned: &[],
                    init_replay: InitReplay::Indexed(&[0]),
                    pruned_checks: true,
                    live: LiveMeta {
                        on: false,
                        state_atoms: 0,
                        step_atoms: 0,
                        atom_names: &[],
                        fair: &[],
                        init: &[],
                        action: &[],
                        checks: &[],
                        tableau: None,
                        solutions: &[],
                        safety_sinks: &[],
                    },
                    intern: None,
                    runtime: None,
                    labels_each_copy: true,
                };
                &META
            }
            fn init() -> &'static [Self::St] {
                static INIT: [[u64; 1]; 1] = [[0]];
                &INIT
            }
            fn load(w: &[u64]) -> Self::St {
                [w[0]]
            }
            fn successors<K: GenSink<Self::St>>(s: &Self::St, _: bool, sink: &mut K) -> u32 {
                if s[0] == 0 {
                    for x in 1..=10_000u64 {
                        sink.generated();
                        sink.emit(&[x]);
                    }
                    10_000
                } else {
                    0
                }
            }
            fn invariants_hold(s: &Self::St) -> u32 {
                INV_CHECKS.fetch_add(1, Ordering::Relaxed);
                u32::from(s[0] != 0)
            }
            fn fingerprint(s: &Self::St) -> u64 {
                s[0] + 1
            }
            fn fingerprint_hi(s: &Self::St) -> u64 {
                Self::fingerprint(s)
            }
            fn fp(s: &Self::St) -> u64 {
                Self::fingerprint(s)
            }
            fn narrow<V: crate::generated::Narrow<Self>>(v: V) -> Option<V::Out> {
                Some(v.run())
            }
            fn slot_of(fp: u64, cap: u64) -> u64 {
                fp % cap
            }
            fn live_state(_: &Self::St, _: bool, _: &mut [u64]) -> u32 {
                0
            }
            fn live_step(_: &Self::St, _: &Self::St, _: bool, _: &mut [u64]) -> u32 {
                0
            }
            fn live_tableau(_: &Self::St, _: &mut [u64]) -> u32 {
                0
            }
            fn live_init(_: &Self::St, _: &mut [u64]) -> Option<u32> {
                None
            }
            fn step_fault(_: &Self::St, _: &Self::St) -> u32 {
                0
            }
            fn atom_fault(_: &Self::St, _: &Self::St, _: u32) -> u32 {
                0
            }
            fn decode_var(_: &Self::St, _: usize) -> Result<Val> {
                unreachable!()
            }
            fn fmt_var(_: &Self::St, _: usize, _: &mut String) -> Result<()> {
                unreachable!()
            }
            fn traced_successors(s: &Self::St, f: &mut dyn FnMut(u32, &Self::St)) {
                if s[0] == 0 {
                    f(0, &[1]);
                }
            }
            fn traced_pruned(_: &Self::St, _: &mut dyn FnMut(u32, u32, &[u64])) {}
            fn decode_pruned_var(_: &Self::St, _: u32, _: &[u64], _: usize) -> Result<Val> {
                unreachable!()
            }
            fn decode_init_pruned_var(_: usize, _: usize) -> Result<Val> {
                unreachable!()
            }
            fn fmt_pruned_var(_: &Self::St, _: u32, _: &[u64], _: usize, _: &mut String) -> Result<()> {
                unreachable!()
            }
            fn fmt_init_pruned_var(_: usize, _: usize, _: &mut String) -> Result<()> {
                unreachable!()
            }
            fn overflow_action(_: &Self::St, _: PrunedChecks) -> Option<OverflowAction> {
                None
            }
            fn decode_overflow_var(_: &Self::St, _: PrunedChecks, _: usize) -> Result<Val> {
                unreachable!()
            }
        }

        for limit in [None, Some(16), Some(100_000)] {
            INV_CHECKS.store(0, Ordering::Relaxed);
            let settled = first_inv_event::<WideFail>(PrunedChecks::Checked, 1, limit)
                .unwrap()
                .unwrap();
            assert_eq!(settled.first.code(), 1);
            // only Init (0) and the first failing successor (1) are checked, never the other 9,999
            assert_eq!(INV_CHECKS.load(Ordering::Relaxed), 2, "first_inv_event limit={limit:?}");
        }
        INV_CHECKS.store(0, Ordering::Relaxed);
        let path = reconstruct::<WideFail>(Target::Invariant(1), PrunedChecks::Checked, 1, 100_000)
            .unwrap();
        assert_eq!(path.states.len(), 2);
        assert_eq!(INV_CHECKS.load(Ordering::Relaxed), 2, "reconstruct single target");
    }

    #[test]
    fn settle_past_limit_drops_host_register_snapshots() {
        let _runtime = crate::rt::test_support::runtime_alone();
        use crate::generated::{LiveMeta, ModelCode, SpecMeta};
        use crate::rt::RuntimeMeta;

        struct RegChain;
        impl Spec for RegChain {
            const W: usize = 1;
            type St = [u64; 1];
            type Fp = u64;
            fn meta() -> &'static SpecMeta {
                static RT: RuntimeMeta = RuntimeMeta {
                    one_worker: true,
                    prints: false,
                    recovery: None,
                    start: || {},
                };
                static META: SpecMeta = SpecMeta {
                    name: "reg_chain",
                    code: ModelCode::Generated(b"reg_chain"),
                    check_deadlock: false,
                    symmetry: false,
                    init_generated: 1,
                    init_error: None,
                    view: false,
                    invariant_names: &["Inv"],
                    inv_one_code: false,
                    dense_key_bits: 0,
                    var_names: &["x"],
                    slot_names: &["Step"],
                    tlc_action_ids: &[],
                    init_pruned: &[],
                    init_replay: InitReplay::Indexed(&[0]),
                    pruned_checks: true,
                    live: LiveMeta {
                        on: false,
                        state_atoms: 0,
                        step_atoms: 0,
                        atom_names: &[],
                        fair: &[],
                        init: &[],
                        action: &[],
                        checks: &[],
                        tableau: None,
                        solutions: &[],
                        safety_sinks: &[],
                    },
                    intern: None,
                    runtime: Some(RT),
                    labels_each_copy: true,
                };
                &META
            }
            fn init() -> &'static [Self::St] {
                static INIT: [[u64; 1]; 1] = [[0]];
                &INIT
            }
            fn load(w: &[u64]) -> Self::St {
                [w[0]]
            }
            fn successors<K: GenSink<Self::St>>(s: &Self::St, _: bool, sink: &mut K) -> u32 {
                if s[0] < 64 {
                    crate::rt::reg_set(true, 0, 1, s[0] as i64);
                    sink.generated();
                    sink.emit(&[s[0] + 1]);
                    1
                } else {
                    0
                }
            }
            fn invariants_hold(s: &Self::St) -> u32 {
                u32::from(s[0] == 64)
            }
            fn fingerprint(s: &Self::St) -> u64 {
                s[0] + 1
            }
            fn fingerprint_hi(s: &Self::St) -> u64 {
                Self::fingerprint(s)
            }
            fn fp(s: &Self::St) -> u64 {
                Self::fingerprint(s)
            }
            fn narrow<V: crate::generated::Narrow<Self>>(v: V) -> Option<V::Out> {
                Some(v.run())
            }
            fn slot_of(fp: u64, cap: u64) -> u64 {
                fp % cap
            }
            fn live_state(_: &Self::St, _: bool, _: &mut [u64]) -> u32 {
                0
            }
            fn live_step(_: &Self::St, _: &Self::St, _: bool, _: &mut [u64]) -> u32 {
                0
            }
            fn live_tableau(_: &Self::St, _: &mut [u64]) -> u32 {
                0
            }
            fn live_init(_: &Self::St, _: &mut [u64]) -> Option<u32> {
                None
            }
            fn step_fault(_: &Self::St, _: &Self::St) -> u32 {
                0
            }
            fn atom_fault(_: &Self::St, _: &Self::St, _: u32) -> u32 {
                0
            }
            fn decode_var(_: &Self::St, _: usize) -> Result<Val> {
                unreachable!()
            }
            fn fmt_var(_: &Self::St, _: usize, _: &mut String) -> Result<()> {
                unreachable!()
            }
            fn traced_successors(s: &Self::St, f: &mut dyn FnMut(u32, &Self::St)) {
                if s[0] == 0 {
                    f(0, &[1]);
                }
            }
            fn traced_pruned(_: &Self::St, _: &mut dyn FnMut(u32, u32, &[u64])) {}
            fn decode_pruned_var(_: &Self::St, _: u32, _: &[u64], _: usize) -> Result<Val> {
                unreachable!()
            }
            fn decode_init_pruned_var(_: usize, _: usize) -> Result<Val> {
                unreachable!()
            }
            fn fmt_pruned_var(_: &Self::St, _: u32, _: &[u64], _: usize, _: &mut String) -> Result<()> {
                unreachable!()
            }
            fn fmt_init_pruned_var(_: usize, _: usize, _: &mut String) -> Result<()> {
                unreachable!()
            }
            fn overflow_action(_: &Self::St, _: PrunedChecks) -> Option<OverflowAction> {
                None
            }
            fn decode_overflow_var(_: &Self::St, _: PrunedChecks, _: usize) -> Result<Val> {
                unreachable!()
            }
        }

        let kept = |c: u32| c != 0;
        let goal = Goal::Invariant { kept: Some(&kept), pruned: None };
        let stop = StopPolicy::SingleInv { code: None, kept: true, kept_stops: true, pruned: true, limit: Some(1) };
        let mut x = HostExpand::<RegChain>::new(1, false, false, stop);
        let reached = reconstruct_goals(&mut x, &[goal], Keep::Settle(1))
            .unwrap()
            .pop()
            .unwrap()
            .unwrap();
        assert_eq!(reached.code, Some(1));
        assert!(reached.path.is_none());
        // Keep::Settle dropped paths past limit=1 and told HostExpand to keep only the frontier
        assert!(x.frontier);
        assert!(x.regs.len() <= 1, "expected <=1 frontier snapshot, got {}", x.regs.len());
    }

    #[test]
    fn multi_chunk_view_does_not_miss_later_invariant_failure() {
        let _runtime = crate::rt::test_support::runtime_alone();
        use crate::generated::{LiveMeta, ModelCode, SpecMeta};

        // level 1 has 1,025 states (0..=1024), spanning two chunks when threads >= 2;
        // parent 0 (chunk 0) emits passing state 2000 with VIEW fp 5000, while parent 1024
        // (chunk 1) emits failing state 2001 with the same VIEW fp 5000 followed by genuine
        // failing state 2002 with fresh fp 5001; chunk 1 must not let the shadowed fp 5000
        // hit suppress or drop state 2002
        struct ViewCollision;
        impl Spec for ViewCollision {
            const W: usize = 1;
            type St = [u64; 1];
            type Fp = u64;
            fn meta() -> &'static SpecMeta {
                static META: SpecMeta = SpecMeta {
                    name: "view_collision",
                    code: ModelCode::Generated(b"view_collision"),
                    check_deadlock: false,
                    symmetry: false,
                    init_generated: 1,
                    init_error: None,
                    view: true,
                    invariant_names: &["Inv"],
                    inv_one_code: false,
                    dense_key_bits: 0,
                    var_names: &["x"],
                    slot_names: &["Step"],
                    tlc_action_ids: &[],
                    init_pruned: &[],
                    init_replay: InitReplay::Indexed(&[0]),
                    pruned_checks: true,
                    live: LiveMeta {
                        on: false,
                        state_atoms: 0,
                        step_atoms: 0,
                        atom_names: &[],
                        fair: &[],
                        init: &[],
                        action: &[],
                        checks: &[],
                        tableau: None,
                        solutions: &[],
                        safety_sinks: &[],
                    },
                    intern: None,
                    runtime: None,
                    labels_each_copy: true,
                };
                &META
            }
            fn init() -> &'static [Self::St] {
                static INIT: [[u64; 1]; 1] = [[0]];
                &INIT
            }
            fn load(w: &[u64]) -> Self::St {
                [w[0]]
            }
            fn successors<K: GenSink<Self::St>>(s: &Self::St, _: bool, sink: &mut K) -> u32 {
                match s[0] {
                    0 => {
                        for k in 1..=1025u64 {
                            sink.generated();
                            sink.emit(&[k]);
                        }
                        1025
                    }
                    1 => {
                        sink.generated();
                        sink.emit(&[2000]);
                        1
                    }
                    1025 => {
                        sink.generated();
                        sink.emit(&[2001]);
                        sink.generated();
                        sink.emit(&[2002]);
                        2
                    }
                    _ => 0,
                }
            }
            fn invariants_hold(s: &Self::St) -> u32 {
                u32::from(matches!(s[0], 2001 | 2002))
            }
            fn fingerprint(s: &Self::St) -> u64 {
                match s[0] {
                    2000 | 2001 => 5000,
                    2002 => 5001,
                    x => x + 1,
                }
            }
            fn fingerprint_hi(s: &Self::St) -> u64 {
                Self::fingerprint(s)
            }
            fn fp(s: &Self::St) -> u64 {
                Self::fingerprint(s)
            }
            fn narrow<V: crate::generated::Narrow<Self>>(v: V) -> Option<V::Out> {
                Some(v.run())
            }
            fn slot_of(fp: u64, cap: u64) -> u64 {
                fp % cap
            }
            fn live_state(_: &Self::St, _: bool, _: &mut [u64]) -> u32 {
                0
            }
            fn live_step(_: &Self::St, _: &Self::St, _: bool, _: &mut [u64]) -> u32 {
                0
            }
            fn live_tableau(_: &Self::St, _: &mut [u64]) -> u32 {
                0
            }
            fn live_init(_: &Self::St, _: &mut [u64]) -> Option<u32> {
                None
            }
            fn step_fault(_: &Self::St, _: &Self::St) -> u32 {
                0
            }
            fn atom_fault(_: &Self::St, _: &Self::St, _: u32) -> u32 {
                0
            }
            fn decode_var(_: &Self::St, _: usize) -> Result<Val> {
                unreachable!()
            }
            fn fmt_var(_: &Self::St, _: usize, _: &mut String) -> Result<()> {
                unreachable!()
            }
            fn traced_successors(s: &Self::St, f: &mut dyn FnMut(u32, &Self::St)) {
                match s[0] {
                    0 => {
                        for k in 1..=1025u64 {
                            f(0, &[k]);
                        }
                    }
                    1 => f(0, &[2000]),
                    1025 => {
                        f(0, &[2001]);
                        f(0, &[2002]);
                    }
                    _ => {}
                }
            }
            fn traced_pruned(_: &Self::St, _: &mut dyn FnMut(u32, u32, &[u64])) {}
            fn decode_pruned_var(_: &Self::St, _: u32, _: &[u64], _: usize) -> Result<Val> {
                unreachable!()
            }
            fn decode_init_pruned_var(_: usize, _: usize) -> Result<Val> {
                unreachable!()
            }
            fn fmt_pruned_var(_: &Self::St, _: u32, _: &[u64], _: usize, _: &mut String) -> Result<()> {
                unreachable!()
            }
            fn fmt_init_pruned_var(_: usize, _: usize, _: &mut String) -> Result<()> {
                unreachable!()
            }
            fn overflow_action(_: &Self::St, _: PrunedChecks) -> Option<OverflowAction> {
                None
            }
            fn decode_overflow_var(_: &Self::St, _: PrunedChecks, _: usize) -> Result<Val> {
                unreachable!()
            }
        }

        for threads in [1, 2] {
            for limit in [None, Some(100_000)] {
                let settled = first_inv_event::<ViewCollision>(PrunedChecks::Checked, threads, limit)
                    .unwrap()
                    .unwrap_or_else(|| panic!("missed failure with threads={threads}, limit={limit:?}"));
                assert!(
                    matches!(settled.first, FirstInv::Kept(1)),
                    "threads={threads}, limit={limit:?}: {:?}",
                    settled.first
                );
            }
            let path = reconstruct::<ViewCollision>(
                Target::Invariant(1),
                PrunedChecks::Checked,
                threads,
                100_000,
            )
            .unwrap_or_else(|e| panic!("reconstruct failed with threads={threads}: {e}"));
            assert_eq!(path.states, vec![[0], [1025], [2002]], "threads={threads}");
        }
    }
}
