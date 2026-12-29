//! The models warpspec-gen wrote (model/gen/*.rs), as the `Spec` trait each generated module
//! implements through `models!`, and what every driver over it shares: how a run names its
//! model, how a check fails and where the search stopped

use std::sync::atomic::{AtomicU64, Ordering};

use color_eyre::eyre::{Report, Result, bail, eyre};
use serde_json::{Value, json};

use super::{ERR_DEADLOCK, ERR_ENCODING, ERR_INVARIANT, Totals, check_err, cset, err_message};
use crate::trace;
pub(crate) use warpspec_store::spill::first_failure;
pub use warpspec_store::fp::{Fp128, FpKey};

/// Refuses liveness PROPERTIES under both a VIEW and a SYMMETRY. Under a VIEW the graph's
/// nodes are views, each the first state found with it, as TLC's are; under SYMMETRY too the
/// temporal pass walks single states, whose fingerprints are not their views
pub(crate) fn view_liveness_ok<P: Spec>() -> Result<()> {
    if P::meta().view && P::meta().symmetry {
        return Err(Report::new(crate::HostStop::need_skip_liveness(
            "liveness PROPERTIES under both the cfg's VIEW and SYMMETRY are not supported: the liveness pass under SYMMETRY walks single states, which a VIEW would merge (--skip-liveness checks safety only)",
        )));
    }
    if P::meta().view && P::meta().live.tableau.is_none() {
        return Err(Report::new(crate::HostStop::need_skip_liveness(
            "liveness PROPERTIES under the cfg's VIEW need a model library of ABI version 11 or later, which lists the state atoms TLC tests on each successor (regenerate the library, or --skip-liveness checks safety only)",
        )));
    }
    Ok(())
}

/// A generated model's `INIT`: its initial states listed, or, for a model with too many to
/// list, runs `(first, step, n)`, each the `n` states `first + i * step`, word by word with
/// wrapping
pub trait InitTable<const W: usize> {
    /// The states, expanded into `once` the first time where they are runs
    fn states(&'static self, once: &'static std::sync::OnceLock<Vec<[u64; W]>>) -> &'static [[u64; W]];
}

impl<const W: usize, const N: usize> InitTable<W> for [[u64; W]; N] {
    fn states(&'static self, _: &'static std::sync::OnceLock<Vec<[u64; W]>>) -> &'static [[u64; W]] {
        self
    }
}

impl<const W: usize> InitTable<W> for &'static [([u64; W], [u64; W], u64)] {
    fn states(&'static self, once: &'static std::sync::OnceLock<Vec<[u64; W]>>) -> &'static [[u64; W]] {
        once.get_or_init(|| {
            let mut out = Vec::new();
            for (first, step, n) in self.iter() {
                out.extend((0..*n).map(|i| std::array::from_fn(|k| first[k].wrapping_add(step[k].wrapping_mul(i)))));
            }
            out
        })
    }
}

pub use warpspec_abi::trace_recovery::BuildOutcome;

/// One enabled build the ordered walk reports: the physical slot that made it, the copies
/// TLC counts of it, the slot's cursor before it and the successor it built, partial for a
/// failed build or a fork
#[derive(Clone, Copy, Debug)]
pub struct OrderedBuild<'a, St> {
    pub slot: u32,
    pub copies: u32,
    pub cursor: &'a [u64],
    pub outcome: BuildOutcome,
    pub state: &'a St,
}

/// How a model's ordered walk over one state ended
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OrderedWalk {
    /// The walk ran, returning the copies it counted through the last build it reported,
    /// saturating at `u32::MAX`
    Walked(u32),
    /// The model has no ordered walk
    Missing,
    /// The walk reported an event the ordered walk never writes, or a build whose operands
    /// contradict its outcome
    Malformed,
}

/// The sink of the stand-in walk `models!` compiles for a model written before the ordered
/// walk, which has none of its own
#[doc(hidden)]
pub trait MissingOrderedWalk<St> {
    /// Walks `s` as the model's own walks allow, returning what the ordered walk would
    fn without_walk(&mut self, s: &St) -> u32;
}

/// What the drivers need from one generated model
pub trait Spec: 'static {
    /// Words per state
    const W: usize;
    /// Whether the model may need a liveness pass: false only for a model compiled in whose
    /// cfg has no liveness PROPERTIES. A constant once the model is known, so such a model's
    /// build compiles none of the passes (`cpu_live`), which keeps a batch of large generated
    /// models within its build time
    const LIVE: bool = true;
    /// The model's own words per state, the first of the `W` its states hold; the rest are
    /// zero padding a model the drivers run at a wider width has
    fn words() -> usize {
        Self::W
    }
    type St: Copy + Send + Sync + AsRef<[u64]> + 'static;
    /// The model's names, counts and liveness tables
    fn meta() -> &'static SpecMeta;
    fn init() -> &'static [Self::St];
    /// Initial occurrences with a concrete row but no visited key
    fn unkeyed_init() -> Vec<warpspec_abi::wire::claim::UnkeyedInit> {
        Vec::new()
    }
    /// The state packed in the first `W` words of `w`
    fn load(w: &[u64]) -> Self::St;
    /// Expands `s` into `sink`; returns the successors Next generated (0 is a deadlock)
    fn successors<K: GenSink<Self::St>>(s: &Self::St, inline: bool, sink: &mut K) -> u32;
    /// 0 when every invariant holds, else the code of the first that fails (`InvFailure`)
    fn invariants_hold(s: &Self::St) -> u32;
    /// Calls `f` with the code of each invariant that fails in `s`, in the cfg's order, as TLC's
    /// `-continue` checks every one on an initial state. A model that cannot check them one by
    /// one, such as a model library without the ABI's `invariant_failed`, reports the first alone
    fn invariant_failures(s: &Self::St, f: &mut dyn FnMut(u32)) {
        let code = Self::invariants_hold(s);
        if code != 0 {
            f(code);
        }
    }
    /// The 64-bit fingerprint, never 0: the key of a 64-bit run, and the low word of a 128-bit
    /// run's. Every set that tells states apart keys on [`Spec::fp`] instead
    fn fingerprint(s: &Self::St) -> u64;
    /// Refuse a wide search before it calls a missing second hash
    fn fp128_support() -> Result<()> { Ok(()) }
    /// A second 64-bit hash of what `fingerprint` hashes, independent of it and never 0, which
    /// a `--fp128` run pairs with it
    fn fingerprint_hi(s: &Self::St) -> u64;
    /// The key every set that tells this model's states apart holds: the 64-bit fingerprint,
    /// or under `--fp128` ([`Wide`]) the 128-bit one
    type Fp: FpKey;
    /// The key of `s`
    fn fp(s: &Self::St) -> Self::Fp;
    /// Runs `v`, which only a 64-bit key can run, when this model's key is the 64-bit
    /// fingerprint; None for a model keyed on 128 bits ([`Wide`]), which such a mode refuses
    fn narrow<V: Narrow<Self>>(v: V) -> Option<V::Out>
    where
        Self: Sized;
    /// Whether [`Self::slot_of`] is the standard `((fp >> 32) * cap) >> 32` shift-multiply hash
    const STANDARD_SLOT_HASH: bool = false;
    fn slot_of(fp: u64, cap: u64) -> u64;
    /// Sets the bits of the state atoms that hold in `s`, an initial state when `init` is set;
    /// nonzero names an atom that failed
    fn live_state(s: &Self::St, init: bool, out: &mut [u64]) -> u32;
    /// Sets the bits of the step atoms that hold on `s -> t`, a transition Next generated when
    /// `real` is set; nonzero names an atom that failed
    fn live_step(s: &Self::St, t: &Self::St, real: bool, out: &mut [u64]) -> u32;
    /// Sets the bits of the state atoms [`LiveMeta::tableau`] lists that hold in `s`, evaluating
    /// no other atom; nonzero names an atom that failed
    fn live_tableau(s: &Self::St, out: &mut [u64]) -> u32;
    /// Sets the bits of the state atoms of the PROPERTIES' initial predicates that hold in
    /// `s`, evaluating no other atom, in [`LiveMeta::init`]'s order; nonzero names one that
    /// failed, past which none is evaluated. None for a model that cannot evaluate them alone
    fn live_init(s: &Self::St, out: &mut [u64]) -> Option<u32>;
    /// The `FAULT_*` code of the first check that fails among the PROPERTY's `[][A]_v`
    /// conjuncts on the transition `s -> t`, which `live_step` reports only as an error; 0
    /// when none does or the model cannot tell
    fn step_fault(s: &Self::St, t: &Self::St) -> u32;
    /// The `FAULT_*` code of the first check that fails in liveness atom `k`, counting the
    /// state atoms and then the step atoms as `LiveMeta::atom_names` does: a state atom on
    /// `s`, a step atom on `s -> t`. `live_state` and `live_step` report only that an atom
    /// raised; 0 when none of its checks fails or the model cannot tell
    fn atom_fault(s: &Self::St, t: &Self::St, k: u32) -> u32;
    /// Variable `i` of `s` as a TLA+ value
    fn decode_var(s: &Self::St, i: usize) -> Result<trace::Val>;
    /// Variable `i` of `s` as TLA+ text
    fn fmt_var(s: &Self::St, i: usize, out: &mut String) -> Result<()>;
    /// Calls `f` with each successor of `s` and the slot that built it
    fn traced_successors(s: &Self::St, f: &mut dyn FnMut(u32, &Self::St));
    /// Refuse a search before it calls a missing ordered walk
    fn ordered_support() -> Result<()> { Ok(()) }
    /// Runs the model's ordered walk (`traced_ordered`) over `s`, calling `visit` with every
    /// enabled build in `successors`' order until it returns true. A model without the walk,
    /// such as one loaded through the model ABI, answers [`OrderedWalk::Missing`]
    fn ordered_builds(_: &Self::St, _: &mut dyn FnMut(OrderedBuild<'_, Self::St>) -> bool) -> OrderedWalk {
        OrderedWalk::Missing
    }
    /// Faster non-panicking ordered walk that omits build cursors for callers that only need
    /// slot, copy count, outcome, and state
    fn lean_builds<F: FnMut(u32, u32, BuildOutcome, &Self::St) -> bool>(s: &Self::St, visit: &mut F) -> OrderedWalk {
        Self::ordered_builds(s, &mut |b| visit(b.slot, b.copies, b.outcome, b.state))
    }
    /// Calls `f` with the slot, failure code and starting cursor of each successor of `s` that
    /// CONSTRAINT or ACTION_CONSTRAINT prunes and that fails a check TLC still makes on it
    fn traced_pruned(s: &Self::St, f: &mut dyn FnMut(u32, u32, &[u64]));
    /// Variable `i` of the pruned successor slot `k` builds from `s` with its cursor at `it`
    fn decode_pruned_var(s: &Self::St, k: u32, it: &[u64], i: usize) -> Result<trace::Val>;
    /// Variable `i` of the initial state at index `j` of `SpecMeta::init_pruned`
    fn decode_init_pruned_var(j: usize, i: usize) -> Result<trace::Val>;
    /// `decode_pruned_var` as TLA+ text
    fn fmt_pruned_var(s: &Self::St, k: u32, it: &[u64], i: usize, out: &mut String) -> Result<()>;
    /// `decode_init_pruned_var` as TLA+ text
    fn fmt_init_pruned_var(j: usize, i: usize, out: &mut String) -> Result<()>;
    /// The action that, from `s`, overflows the state encoding or raises an evaluation error,
    /// or `None` when none does. A run that `checks` pruned states also stops on a pruned
    /// successor whose sequence its slot cut short, so the first such slot in Next's order
    /// counts too
    fn overflow_action(s: &Self::St, checks: crate::trace::PrunedChecks) -> Option<OverflowAction>;
    /// The first action from `s` that fails in Next itself ([`Stage::Next`]), skipping any
    /// build whose check failed only in CONSTRAINT or ACTION_CONSTRAINT, which TLC does not
    /// evaluate when rebuilding a trace's last step
    fn next_overflow_action(s: &Self::St, checks: crate::trace::PrunedChecks) -> NextOverflow {
        match Self::overflow_action(s, checks) {
            None => NextOverflow::None,
            Some(OverflowAction::Slot { stage, .. }) if stage.is_pruning() => NextOverflow::Unknown,
            Some(a) => NextOverflow::Action(a),
        }
    }
    /// Variable `i` of the successor whose CONSTRAINT or ACTION_CONSTRAINT check stopped the
    /// build `overflow_action` names from `s`, which Next had built
    /// ([`Stage::Constraint`] or [`Stage::ActionConstraint`]); an error for a build stopped in
    /// Next, or a model that cannot decode it
    fn decode_overflow_var(s: &Self::St, checks: crate::trace::PrunedChecks, i: usize) -> Result<trace::Val>;
}

/// A computation that only a model keyed on the 64-bit fingerprint runs, such as the compact
/// set, the spill tier and the coloring liveness pass, which hold 64-bit keys. A model runs it
/// through [`Spec::narrow`], which a model keyed on 128 bits answers with None
pub trait Narrow<P: Spec> {
    type Out;
    fn run(self) -> Self::Out
    where
        P: Spec<Fp = u64>;
}

/// The model `P` keyed on 128-bit fingerprints (`--fp128`): `P::fingerprint` beside
/// `P::fingerprint_hi`. It behaves exactly as `P` does but for the key its sets hold, so a
/// 64-bit collision that would merge two states keeps them apart
pub struct Wide<P>(std::marker::PhantomData<P>);

impl<P: Spec> Spec for Wide<P> {
    const W: usize = P::W;
    const LIVE: bool = P::LIVE;
    type St = P::St;
    type Fp = Fp128;

    fn words() -> usize {
        P::words()
    }

    fn meta() -> &'static SpecMeta {
        P::meta()
    }

    fn init() -> &'static [Self::St] {
        P::init()
    }

    fn unkeyed_init() -> Vec<warpspec_abi::wire::claim::UnkeyedInit> {
        P::unkeyed_init()
    }

    fn load(w: &[u64]) -> Self::St {
        P::load(w)
    }

    #[inline(always)]
    fn successors<K: GenSink<Self::St>>(s: &Self::St, inline: bool, sink: &mut K) -> u32 {
        P::successors(s, inline, sink)
    }

    #[inline(always)]
    fn invariants_hold(s: &Self::St) -> u32 {
        P::invariants_hold(s)
    }

    fn invariant_failures(s: &Self::St, f: &mut dyn FnMut(u32)) {
        P::invariant_failures(s, f)
    }

    #[inline(always)]
    fn fingerprint(s: &Self::St) -> u64 {
        P::fingerprint(s)
    }

    fn fp128_support() -> Result<()> { P::fp128_support() }

    fn ordered_support() -> Result<()> { P::ordered_support() }

    #[inline(always)]
    fn fingerprint_hi(s: &Self::St) -> u64 {
        P::fingerprint_hi(s)
    }

    #[inline(always)]
    fn fp(s: &Self::St) -> Fp128 {
        // a 128-bit slot whose high word is 0 reads as one an insert has not published yet, so
        // a model whose second hash broke its contract would hang a probe; 0 takes 1's place, as
        // the generated hash's own `if h == 0 { 1 }` does
        Fp128 { lo: P::fingerprint(s), hi: P::fingerprint_hi(s).max(1) }
    }

    fn narrow<V: Narrow<Self>>(_: V) -> Option<V::Out> {
        None
    }

    const STANDARD_SLOT_HASH: bool = P::STANDARD_SLOT_HASH;

    #[inline(always)]
    fn slot_of(fp: u64, cap: u64) -> u64 {
        P::slot_of(fp, cap)
    }

    fn live_state(s: &Self::St, init: bool, out: &mut [u64]) -> u32 {
        P::live_state(s, init, out)
    }

    fn live_step(s: &Self::St, t: &Self::St, real: bool, out: &mut [u64]) -> u32 {
        P::live_step(s, t, real, out)
    }

    fn live_tableau(s: &Self::St, out: &mut [u64]) -> u32 {
        P::live_tableau(s, out)
    }

    fn live_init(s: &Self::St, out: &mut [u64]) -> Option<u32> {
        P::live_init(s, out)
    }

    fn step_fault(s: &Self::St, t: &Self::St) -> u32 {
        P::step_fault(s, t)
    }

    fn atom_fault(s: &Self::St, t: &Self::St, k: u32) -> u32 {
        P::atom_fault(s, t, k)
    }

    fn decode_var(s: &Self::St, i: usize) -> Result<trace::Val> {
        P::decode_var(s, i)
    }

    fn fmt_var(s: &Self::St, i: usize, out: &mut String) -> Result<()> {
        P::fmt_var(s, i, out)
    }

    fn traced_successors(s: &Self::St, f: &mut dyn FnMut(u32, &Self::St)) {
        P::traced_successors(s, f)
    }

    fn traced_pruned(s: &Self::St, f: &mut dyn FnMut(u32, u32, &[u64])) {
        P::traced_pruned(s, f)
    }

    fn decode_pruned_var(s: &Self::St, k: u32, it: &[u64], i: usize) -> Result<trace::Val> {
        P::decode_pruned_var(s, k, it, i)
    }

    fn decode_init_pruned_var(j: usize, i: usize) -> Result<trace::Val> {
        P::decode_init_pruned_var(j, i)
    }

    fn fmt_pruned_var(s: &Self::St, k: u32, it: &[u64], i: usize, out: &mut String) -> Result<()> {
        P::fmt_pruned_var(s, k, it, i, out)
    }

    fn fmt_init_pruned_var(j: usize, i: usize, out: &mut String) -> Result<()> {
        P::fmt_init_pruned_var(j, i, out)
    }

    fn overflow_action(s: &Self::St, checks: crate::trace::PrunedChecks) -> Option<OverflowAction> {
        P::overflow_action(s, checks)
    }

    fn next_overflow_action(s: &Self::St, checks: crate::trace::PrunedChecks) -> NextOverflow {
        P::next_overflow_action(s, checks)
    }

    fn decode_overflow_var(s: &Self::St, checks: crate::trace::PrunedChecks, i: usize) -> Result<trace::Val> {
        P::decode_overflow_var(s, checks, i)
    }
}

/// The error a mode that keeps 64-bit keys stops a `--fp128` run with, before it searches
pub(crate) fn fp128_refused(mode: &str) -> Report {
    Report::new(crate::HostStop::usage(
        format!("--fp128 keys the visited set on 128-bit fingerprints, which {mode} cannot hold: it keeps 64-bit keys"),
        Some("rerun without --fp128"),
    ))
}

/// What stopped a slot computing its successor, which the search reports as an overflow:
/// the model's `fault` tells them apart on the trace's last state
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fault {
    /// A value fell outside the state encoding, or the model cannot tell which check failed
    Overflow,
    /// A compiled trap stopped the run with a typed [`warpspec_abi::TrapReason`]
    Trap(warpspec_abi::TrapReason),
    /// An error TLC's evaluator raises too, such as a function applied outside its domain
    Eval,
    /// An error a standard module's operator raises too, such as `\div` by zero or
    /// `Tail(<<>>)`, which TLC's breadth-first search exits on with its generic code rather
    /// than its evaluation failure's
    Module,
    /// An unassigned identifier/prime error (`EC.TLC_CONFIG_UNDEFINED_OR_NO_OPERATOR`, exit
    /// 151 on an initial state's liveness atom)
    Undefined,
    /// An evaluation error whose core vs standard-module class could not be proven statically
    Unknown,
    /// An Assert whose first argument is FALSE, which TLC reports apart
    Assert,
}

/// The bits of a model's `fault` code that name the [`Fault`]
pub const FAULT_KIND: u32 = warpspec_abi::FAULT_KIND_MASK;

/// Set in a model's `FAULT_*` code when the check that failed is the state CONSTRAINT's, on the
/// successor Next built ([`Stage::Constraint`])
pub const FAULT_CONSTRAINT: u32 = warpspec_abi::FAULT_CONSTRAINT;
/// Set in a model's `FAULT_*` code when the check that failed is the ACTION_CONSTRAINT's, on
/// `(source, successor)` Next built ([`Stage::ActionConstraint`])
pub const FAULT_ACTION_CONSTRAINT: u32 = warpspec_abi::FAULT_ACTION_CONSTRAINT;
/// Mask for either pruning check (`FAULT_CONSTRAINT | FAULT_ACTION_CONSTRAINT`)
pub const FAULT_PRUNING: u32 = warpspec_abi::FAULT_PRUNING;
/// Set beside an evaluation error's code where a standard module's operator raised it
/// ([`Fault::Module`]), from ABI version 15
pub const FAULT_MODULE: u32 = warpspec_abi::FAULT_MODULE;
/// Set beside an evaluation error's code where an unassigned primed variable raised
/// `EC.TLC_CONFIG_UNDEFINED_OR_NO_OPERATOR` ([`Fault::Undefined`])
pub const FAULT_UNDEFINED: u32 = warpspec_abi::FAULT_UNDEFINED;
/// Set beside an evaluation error's code where core vs standard-module error class is unknown
/// ([`Fault::Unknown`])
pub const FAULT_UNKNOWN: u32 = warpspec_abi::FAULT_UNKNOWN;
/// Bit shift of the 4-bit [`warpspec_abi::TrapReason`] field beside [`warpspec_abi::FAULT_OVERFLOW`]
pub const FAULT_TRAP_SHIFT: u32 = warpspec_abi::FAULT_TRAP_SHIFT;
/// Mask of the 4-bit [`warpspec_abi::TrapReason`] field beside [`warpspec_abi::FAULT_OVERFLOW`]
pub const FAULT_TRAP_MASK: u32 = warpspec_abi::FAULT_TRAP_MASK;

/// Where the check that stopped a slot ran, which decides what TLC generated before it stopped
/// and which predicate explains a `--tlc-ints` overflow
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stage {
    /// In Next, before it built the successor: TLC never generated it
    Next,
    /// In the state CONSTRAINT, on the successor Next built: TLC counts it as generated, and
    /// its trace ends at it
    Constraint,
    /// In the ACTION_CONSTRAINT, on `(source, successor)` Next built: TLC counts it as
    /// generated, and its trace ends at it
    ActionConstraint,
}

impl Stage {
    /// The stage a model's `FAULT_*` code names
    pub fn of_code(code: u32) -> Self {
        match warpspec_abi::FaultStage::of_code(code) {
            warpspec_abi::FaultStage::Next => Self::Next,
            warpspec_abi::FaultStage::Constraint => Self::Constraint,
            warpspec_abi::FaultStage::ActionConstraint => Self::ActionConstraint,
        }
    }

    /// The stage flag bits for a model's `FAULT_*` code
    pub fn flag(self) -> u32 {
        match self {
            Self::Next => warpspec_abi::FaultStage::Next.flag(),
            Self::Constraint => warpspec_abi::FaultStage::Constraint.flag(),
            Self::ActionConstraint => warpspec_abi::FaultStage::ActionConstraint.flag(),
        }
    }

    /// Whether the check ran on the successor Next already built (`CONSTRAINT` or
    /// `ACTION_CONSTRAINT`)
    pub fn is_pruning(self) -> bool {
        matches!(self, Self::Constraint | Self::ActionConstraint)
    }

    /// The wire name in the trace's `violation.stage`
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Next => warpspec_abi::FaultStage::Next.as_wire(),
            Self::Constraint => warpspec_abi::FaultStage::Constraint.as_wire(),
            Self::ActionConstraint => warpspec_abi::FaultStage::ActionConstraint.as_wire(),
        }
    }

    /// Parses a wire name from the trace's `violation.stage`
    pub fn parse(s: &str) -> Option<Self> {
        match warpspec_abi::FaultStage::from_wire(s)? {
            warpspec_abi::FaultStage::Next => Some(Self::Next),
            warpspec_abi::FaultStage::Constraint => Some(Self::Constraint),
            warpspec_abi::FaultStage::ActionConstraint => Some(Self::ActionConstraint),
        }
    }
}

impl From<warpspec_abi::FaultCause> for Fault {
    fn from(cause: warpspec_abi::FaultCause) -> Self {
        use warpspec_abi::FaultCause;
        match cause {
            FaultCause::EncodingLimit => Self::Overflow,
            FaultCause::Trap(reason) => Self::Trap(reason),
            FaultCause::EvalError => Self::Eval,
            FaultCause::ModuleError => Self::Module,
            FaultCause::UndefinedIdent => Self::Undefined,
            FaultCause::UnknownError => Self::Unknown,
            FaultCause::AssertFalse => Self::Assert,
        }
    }
}

impl Fault {
    /// The model's `FAULT_*` code, without its [`FAULT_PRUNING`] flag: 1 an overflow (with
    /// optional [`FAULT_TRAP_MASK`] bits naming a [`warpspec_abi::TrapReason`]), 2 an
    /// evaluation error (with [`FAULT_MODULE`] a standard module's), 3 a false Assert; `None`
    /// for 0, no fault, or a code no model writes
    pub fn from_code(code: u32) -> Option<Self> {
        warpspec_abi::FaultCause::from_code(code).map(Self::from)
    }

    /// The model's `FAULT_*` code, with no stage flag
    pub fn code(self) -> u32 {
        match self {
            Self::Overflow => warpspec_abi::FaultCause::EncodingLimit.to_base_code(),
            Self::Trap(reason) => warpspec_abi::FaultCause::Trap(reason).to_base_code(),
            Self::Eval => warpspec_abi::FaultCause::EvalError.to_base_code(),
            Self::Module => warpspec_abi::FaultCause::ModuleError.to_base_code(),
            Self::Undefined => warpspec_abi::FaultCause::UndefinedIdent.to_base_code(),
            Self::Unknown => warpspec_abi::FaultCause::UnknownError.to_base_code(),
            Self::Assert => warpspec_abi::FaultCause::AssertFalse.to_base_code(),
        }
    }

    /// Whether this fault is a compiled non-TLC stop (bare encoding limit or typed trap)
    pub fn is_non_tlc_stop(self) -> bool {
        matches!(self, Self::Overflow | Self::Trap(_))
    }

    /// The typed [`warpspec_abi::TrapReason`], when this fault is a compiled trap
    pub fn trap_reason(self) -> Option<warpspec_abi::TrapReason> {
        match self {
            Self::Trap(reason) => Some(reason),
            Self::Overflow
            | Self::Eval
            | Self::Module
            | Self::Undefined
            | Self::Unknown
            | Self::Assert => None,
        }
    }

    /// The trace's `violation.kind` for a successor that failed this way; every raised error
    /// also carries its explicit `raised` class (`Raised::name`)
    pub fn kind(self) -> warpspec_abi::wire::ViolationKind {
        use warpspec_abi::wire::ViolationKind;
        match self {
            Self::Overflow | Self::Trap(_) => ViolationKind::Encoding,
            Self::Eval | Self::Module | Self::Undefined | Self::Unknown => ViolationKind::Evaluation,
            Self::Assert => ViolationKind::Assert,
        }
    }
}

/// An error TLC raises too, which it tells apart by its exit code: a false Assert, a standard
/// module's error, which TLC's breadth-first search exits on with its generic code, an
/// unassigned identifier/prime error, an unknown core-vs-module error, or a core evaluator
/// error such as a function applied outside its domain
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Raised {
    Assert,
    Error,
    Module,
    Undefined,
    Unknown,
}

impl Raised {
    /// The error TLC raises for the model's fault, or `None` for one the encoding failed
    pub fn of(f: Option<Fault>) -> Option<Self> {
        match f? {
            Fault::Assert => Some(Self::Assert),
            Fault::Eval => Some(Self::Error),
            Fault::Module => Some(Self::Module),
            Fault::Undefined => Some(Self::Undefined),
            Fault::Unknown => Some(Self::Unknown),
            Fault::Overflow | Fault::Trap(_) => None,
        }
    }

    /// Its name in the runner's JSON
    pub fn name(self) -> &'static str {
        match self {
            Self::Assert => "assert",
            Self::Error => "error",
            Self::Module => "module",
            Self::Undefined => "undefined",
            Self::Unknown => "unknown",
        }
    }

    /// Its class as the ABI's check order names it
    pub fn kind(self) -> warpspec_abi::RaisedKind {
        match self {
            Self::Assert => warpspec_abi::RaisedKind::Assert,
            Self::Error => warpspec_abi::RaisedKind::Core,
            Self::Module => warpspec_abi::RaisedKind::Module,
            Self::Undefined => warpspec_abi::RaisedKind::Undefined,
            Self::Unknown => warpspec_abi::RaisedKind::Unknown,
        }
    }
}

impl From<warpspec_abi::RaisedKind> for Raised {
    fn from(kind: warpspec_abi::RaisedKind) -> Self {
        match kind {
            warpspec_abi::RaisedKind::Assert => Self::Assert,
            warpspec_abi::RaisedKind::Core => Self::Error,
            warpspec_abi::RaisedKind::Module => Self::Module,
            warpspec_abi::RaisedKind::Undefined => Self::Undefined,
            warpspec_abi::RaisedKind::Unknown => Self::Unknown,
        }
    }
}

/// How the successor that stopped an overflow failed, for a run whose trace does not name
/// it: the fault, the site of the check that failed (which picks the flag a wider layout
/// moves just as the trace's would), and the stage where the check ran
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Failed {
    pub fault: Fault,
    pub site: Option<u64>,
    pub stage: Stage,
}

impl Failed {
    /// The trace's `violation` for this failure, with no action named
    pub fn violation(self) -> Value {
        serde_json::to_value(self.detail()).expect("serializable successor fault")
    }

    pub(crate) fn detail(self) -> warpspec_abi::wire::ViolationDetail {
        let raised = Raised::of(Some(self.fault)).map(Raised::kind);
        let stage = (raised.is_some() || self.stage.is_pruning()).then(|| warpspec_abi::FaultStage::of_code(self.stage.flag()));
        warpspec_abi::wire::ViolationDetail { kind: self.fault.kind(), name: None, site: self.site, raised, stage }
    }
}

/// The overflow site a model names for a sequence that a pruned successor's capacity cut
/// short, which the CONSTRAINT bounding the sequence sizes, so no layout flag widens it; no
/// entry of the generator's `site:` table
pub const TRUNCATED_SITE: u64 = warpspec_abi::TRUNCATED_SITE;

/// Whether Next itself fails from a state, skipping CONSTRAINT and ACTION_CONSTRAINT checks
/// that TLC does not evaluate when rebuilding a trace's last step
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NextOverflow {
    /// Every failing build from the state was a pruning check, or none failed
    None,
    /// A build failed in Next itself
    Action(OverflowAction),
    /// A pruning fault occurred and the model provides no `overflow_next` callback to check
    /// whether a later build in Next also fails
    Unknown,
}

/// Why TLC fails rebuilding the counterexample trace's last step
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TraceRebuild {
    /// TLC's printer received no matching successor of the initial state
    NullSuccessor,
    /// The worker recovered the successor the printer missed
    RecoveredNull,
    /// A later successor in the stop's action raises an error TLC raises too
    Raised(Raised),
    /// An action reached rebuilding the trace's last step generates more successors than
    /// TLC's `StateVec` cap (`1_000_000`)
    TooManyNextStates,
}

impl TraceRebuild {
    /// Its JSON name in `trace_rebuild`
    pub fn name(self) -> &'static str {
        match self {
            Self::NullSuccessor | Self::RecoveredNull => "error",
            Self::Raised(r) => r.name(),
            Self::TooManyNextStates => "too_many_next_states",
        }
    }
}

/// The overflow site a model names for a build whose primeless `\E` and `\/` fork one
/// successor past `MULT_MAX` copies, more than a run counts, which no check of the slot's
/// failed and no layout flag widens; no entry of the generator's `site:` table
pub const FORK_SITE: u64 = warpspec_abi::FORK_SITE;

/// The overflow site a model names for a successor that leaves a variable unassigned, which
/// TLC generates and then rejects with its error; no entry of the generator's `site:` table
pub const INCOMPLETE_SITE: u64 = warpspec_abi::INCOMPLETE_SITE;

/// The overflow site a model names for an error TLC raises inside an action composition
/// `A \cdot B`, which TLC reports as its general error; no entry of the generator's `site:`
/// table
pub const COMPOSED_SITE: u64 = warpspec_abi::COMPOSED_SITE;

/// The overflow site a model names for an error TLC raises on a successor it has already
/// counted as generated: one its CONSTRAINT, an ACTION_CONSTRAINT or fingerprinting it
/// raises, all of which TLC's worker evaluates after it counts the successor; no entry of the
/// generator's `site:` table
pub const GENERATED_SITE: u64 = warpspec_abi::GENERATED_SITE;

/// The registers a state's expansion starts from, taken before the model's `successors` runs,
/// which [`overflow_counts`] expands the state again from; none for a model that writes no
/// register, whose expansion reads the same registers whenever it runs
#[derive(Debug, Default)]
pub(crate) struct ExpandFrom(Option<std::collections::BTreeMap<i64, i64>>);

impl ExpandFrom {
    /// The registers now, before the expansion of a state, where the model writes them
    pub(crate) fn now<P: Spec>() -> Self {
        Self(writes_registers::<P>().then(crate::rt::snapshot))
    }

    /// `f`, which expands a state again, run from these registers and printing nothing: a
    /// register the expansion wrote is read again as it read it, and writes on where it
    /// wrote, so a slot reads what a sibling before it wrote. The registers are left as they
    /// were before
    pub(crate) fn again<T>(&self, f: impl FnOnce() -> T) -> T {
        let after = self.0.as_ref().map(|r| {
            let after = crate::rt::snapshot();
            crate::rt::restore(r);
            after
        });
        let was = crate::rt::mute(if after.is_some() { crate::rt::Mute::Prints } else { crate::rt::Mute::All });
        crate::rt::expand_begin();
        let out = f();
        crate::rt::mute(was);
        if let Some(r) = &after {
            crate::rt::restore(r);
        }
        out
    }
}

/// Whether the build that overflowed from `s`, the first in Next's order, is a successor TLC
/// generates and then rejects, one that leaves a variable unassigned or raises an error in
/// its CONSTRAINT, an ACTION_CONSTRAINT or fingerprinting, which counts as generated where one
/// whose evaluation raised an error building it does not. It expands `s` again, so a
/// sink asks only once the model's `successors` returned, printing nothing, from the
/// registers `from` the expansion started with: a register the expansion wrote before the
/// overflow is read again as the expansion read it, so the walk meets the same build. The
/// registers are left as the expansion left them
pub(crate) fn overflow_counts<P: Spec>(s: &P::St, from: &ExpandFrom) -> bool {
    counted_build(overflow_build::<P>(s, from))
}

/// The build that overflowed from `s`, the first in Next's order, found by expanding `s` again
/// as [`overflow_counts`] does
pub(crate) fn overflow_build<P: Spec>(s: &P::St, from: &ExpandFrom) -> Option<OverflowAction> {
    // as `trace::overflow_from` names the action of a behavior's last state
    from.again(|| P::overflow_action(s, crate::trace::PrunedChecks::Unchecked))
}

/// Whether TLC counts the build `action` names as generated before it fails
pub(crate) fn counted_build(action: Option<OverflowAction>) -> bool {
    match action {
        // a site the model names for a successor TLC counted before it failed: one that
        // leaves a variable unassigned, or whose CONSTRAINT, ACTION_CONSTRAINT or
        // fingerprinting raised TLC's error
        Some(OverflowAction::Slot { site: Some(INCOMPLETE_SITE | GENERATED_SITE), .. }) => true,
        // the check ran on the successor Next built, which TLC generated
        Some(OverflowAction::Slot { fault, stage, .. }) => stage.is_pruning() && Raised::of(Some(fault)).is_some(),
        Some(OverflowAction::Unnamed) | None => false,
    }
}

/// The action of Next that overflowed from a state, as far as the model can name it
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OverflowAction {
    /// The first slot, in the order `successors` tries them, whose action overflowed, what
    /// stopped it, the overflow site its failed check left when the model names one (0 for an
    /// error TLC raises too, else an entry of the generator's `site:` table, from 1), and where
    /// that check ran
    Slot { slot: u32, fault: Fault, site: Option<u64>, stage: Stage },
    /// An action overflowed, but the model does not say which: a model library's overflow
    /// event names no slot
    #[cfg_attr(not(feature = "dynamic"), allow(dead_code, reason = "only the dynamic feature loads model libraries"))]
    Unnamed,
}

impl OverflowAction {
    /// How the named slot failed, or None when the model does not name it
    pub fn failed(self) -> Option<Failed> {
        match self {
            Self::Slot { fault, site, stage, .. } => Some(Failed { fault, site, stage }),
            Self::Unnamed => None,
        }
    }
}

/// A model's names and counts. A model compiled into the runner holds it in a static, and one
/// loaded at run time (`model_abi`) builds it once when it is loaded
pub struct SpecMeta {
    pub name: &'static str,
    /// The model's code, which identifies the model a checkpoint belongs to
    pub code: ModelCode,
    /// The cfg's CHECK_DEADLOCK
    pub check_deadlock: bool,
    /// Whether `fingerprint` reduces by the cfg's SYMMETRY, so that one fingerprint stands
    /// for a whole orbit. False for a model from a generator older than `SYMMETRY`
    /// ([`symmetry_of`](crate::symmetry_of)), which refused temporal PROPERTIES under
    /// SYMMETRY. Read for those and by the spill tier, which stops checking a level's new
    /// states once it dropped one whose orbit a later state may share
    pub symmetry: bool,
    /// Init's states as TLC counts them generated, before the CONSTRAINT
    pub init_generated: u64,
    /// Where TLC stops computing the initial states after the last of `init()`, once those are
    /// checked (`init_error`)
    pub init_error: Option<InitStop>,
    /// Whether the cfg's VIEW fingerprints the states, so one fingerprint can stand for several
    pub view: bool,
    /// The cfg's invariants, in the order `invariants_hold` checks them
    pub invariant_names: &'static [&'static str],
    /// Whether `invariants_hold` fails with one code only: one invariant, whose evaluation
    /// raises no error and gives no value outside the encoding. The lowest code a level
    /// reports is then the first failure TLC meets, wherever no pruned state is checked too
    pub inv_one_code: bool,
    /// Used bits of the one packed word that is each state's own key (the generated model's
    /// `DENSE_KEY_BITS`): `fingerprint` mixes the word as it is, so the plain search may keep a
    /// dense bitmap over the word ([`warpspec_store::dense`]) in place of its fingerprint
    /// table. 0 for every other model, and for one from a generator that predates it
    pub dense_key_bits: u32,
    /// The state variables, as `decode_var` numbers them
    pub var_names: &'static [&'static str],
    /// The TLC action of each slot
    pub slot_names: &'static [&'static str],
    /// Ordered TLC action index per slot, empty when the model predates action metadata
    pub tlc_action_ids: &'static [u32],
    /// Init's states the CONSTRAINT prunes that fail a check TLC still makes on them, one
    /// failure code each
    pub init_pruned: &'static [u32],
    /// How Init's states are ordered and when the model's start effects run among their
    /// checks ([`crate::init_order`])
    pub init_replay: InitReplay,
    /// Whether CONSTRAINT or ACTION_CONSTRAINT prunes states TLC still checks
    pub pruned_checks: bool,
    pub live: LiveMeta,
    /// The model's interned-value arena when its states hold handles into it, which a
    /// checkpoint saves and `--recover` restores ([`intern_of`](crate::intern_of))
    pub intern: Option<InternHooks>,
    /// For a model that runs TLC's `TLCGet`, `TLCSet`, `Print` or `PrintT` as it explores
    pub runtime: Option<crate::rt::RuntimeMeta>,
    /// Whether `successors` reports its first overflow where Next meets it among the kept
    /// successors and `traced_successors` reports each copy, which the labeled search behind
    /// `--dump-dot` and `--coverage` reads: every generated model, and a model library of ABI
    /// version 3 on
    pub labels_each_copy: bool,
}
/// A slot group used for trace reconstruction. Older libraries only supply names
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum ActionKey {
    Index(u32),
    Legacy(&'static str),
}

impl SpecMeta {
    pub(crate) fn action_key(&self, slot: u32) -> ActionKey {
        let i = slot as usize;
        match self.tlc_action_ids.get(i) {
            Some(id) => ActionKey::Index(*id),
            None => ActionKey::Legacy(self.slot_names[i]),
        }
    }

    pub(crate) fn single_action(&self) -> bool {
        if self.tlc_action_ids.is_empty() {
            self.slot_names.len() <= 1
        } else {
            self.tlc_action_ids.first() == self.tlc_action_ids.last()
        }
    }
}

/// How a model places Init's states in Init's order and numbers the effects its start does
/// (`RuntimeMeta::start`), which decides when a search does each among Init's checks
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InitReplay {
    /// Each effect is numbered by the place in Init's order of the state Init generated after
    /// it, so the search does it once the states before that place are checked. Holds the place
    /// of each of `init()`'s states, then of each `init_pruned` entry: how many initial states
    /// Init generated before it; empty when the places are the states' own indices, kept states
    /// first. Every generated model, and a model library of ABI version 12 on
    Indexed(&'static [u32]),
    /// A model library before ABI version 12, whose effect numbers say nothing of Init's
    /// order: its kept states come first, and every effect of its start is done before the
    /// first state is checked, as those versions promise
    AllBeforeFirstCheck,
}

impl InitReplay {
    /// The place in Init's order of item `k`: `init()[k]`, or `init_pruned[k - init().len()]`
    pub fn place(self, k: usize) -> u32 {
        match self {
            Self::Indexed(at) => at.get(k).copied().unwrap_or(k as u32),
            Self::AllBeforeFirstCheck => k as u32,
        }
    }

    /// The highest effect number a search does before it checks the state at place `at`
    pub fn effects_through(self, at: u32) -> crate::rt::EffectCut {
        match self {
            Self::Indexed(_) => crate::rt::EffectCut::through(u64::from(at)),
            Self::AllBeforeFirstCheck => crate::rt::EffectCut::ALL,
        }
    }
}

/// Why an operation a model asked of its interned-value arena left no proven answer
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ArenaUnanswered {
    /// The value core declined an operation or hit an arena resource stop; no verdict is
    /// proven, and automatic runs may fall back to the interpreter
    Unsettled(String),
    /// A state or compiled operation named an invalid arena handle; this is an internal
    /// compiler or runtime fault and must never fall back silently
    Internal(String),
}

impl ArenaUnanswered {
    /// Classifies an arena failure into an unsettled stop or an internal fault
    pub fn from_intern(why: &warpspec_intern::Unanswered) -> Self {
        match why {
            warpspec_intern::Unanswered::Declined(_)
            | warpspec_intern::Unanswered::Stopped(_) => Self::Unsettled(why.to_string()),
            warpspec_intern::Unanswered::InvalidHandle(_) => Self::Internal(why.to_string()),
        }
    }

    /// Converts this arena failure into the matching claim stop
    pub(crate) fn into_stop(
        self,
        progress: warpspec_abi::wire::claim::Progress,
    ) -> warpspec_abi::wire::claim::SearchExit {
        match self {
            Self::Unsettled(why) => claim_unsettled(why, progress),
            Self::Internal(why) => claim_internal(why, progress),
        }
    }
}

/// The arena of a generated model whose states hold handles into it, as the generator's
/// `INTERN_HOOKS` names it. A handle means a value only in the arena that issued it, so a
/// checkpoint saves the arena with the states and restores it before the model first runs
#[derive(Clone, Copy)]
pub struct InternHooks {
    /// The arena's snapshot, which preserves every handle
    pub export: fn() -> Vec<u8>,
    /// Restores a snapshot, which fails once the model has used its arena
    pub install: fn(&[u8]) -> Result<(), String>,
    /// Why an operation the model asked of its arena got neither a value nor TLC's error.
    /// The compiled code sees only that the operation failed and raises it as an error, so
    /// a run that met one has no verdict of its own
    pub unanswered: fn() -> Option<ArenaUnanswered>,
}

/// The code a model runs, as a checkpoint identifies it
#[derive(Clone, Copy)]
pub enum ModelCode {
    /// A generated module compiled into the runner, by its source
    Generated(&'static [u8]),
    /// A model library (`model_abi`), by the FNV-1a hash of the file loaded
    #[cfg_attr(not(feature = "dynamic"), allow(dead_code, reason = "only the dynamic feature loads model libraries"))]
    Library(u64),
}

/// What the liveness pass (`liveness.rs`) reads about a model
pub struct LiveMeta {
    /// Whether the cfg's PROPERTIES need the liveness pass
    pub on: bool,
    pub state_atoms: usize,
    pub step_atoms: usize,
    /// Labels of the state atoms, then the step atoms
    pub atom_names: &'static [&'static str],
    /// (strong, ENABLED <<A>>_v state atom, <<A>>_v step atom) per fairness constraint
    pub fair: &'static [(bool, u32, u32)],
    /// (property, state atom) checked on the initial states
    pub init: &'static [(&'static str, u32)],
    /// (property, step atom) checked on every step
    pub action: &'static [(&'static str, u32)],
    /// One tableau per liveness check
    pub checks: &'static [LiveCheck],
    /// The state atoms the tableaux read, which TLC tests on each successor as Next generates
    /// it: under VIEW, a state other than the one its view stands for, whose atoms the graph's
    /// node holds. `None` for a model library older than ABI version 11, which does not list
    /// them
    pub tableau: Option<&'static [u32]>,
    /// TLC's liveness solutions, in evaluation order, giving each solution's `checkAction`,
    /// `checkState`, and ordered particle-tableau predicates
    pub solutions: &'static [LiveSolution],
    /// Per-check safety-temporal accepting sink node index (`u32::MAX` for none), parallel to
    /// [`Self::checks`]; empty when no check has a safety sink or on older generated models
    pub safety_sinks: &'static [u32],
}

/// One TLC liveness solution as a generated model lists it: `(check_action, check_state,
/// init_nodes, tableau_nodes)`. Each `check_action` entry is `atom << 1 | step`, each
/// `check_state` entry is a state atom, and the first `init_nodes` of `tableau_nodes` are
/// initial, each node an ordered slice of state literals `atom << 1 | positive`
pub type LiveSolution = (&'static [u32], &'static [u32], usize, &'static [&'static [u32]]);

/// When TLC first evaluates a state atom on a state, which places an error evaluating it among
/// the search's other failures
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AtomAt {
    /// As TLC finds the state, the atom a tableau's (LiveCheck.addInitState and the tableau
    /// nodes' consistency in addNextState): on an initial state before its invariants, and on
    /// a successor once its source state's successors and their checks are done
    Found,
    /// On an initial state, as a PROPERTY's initial predicate, after its invariants
    Initial,
    /// As TLC expands the state, once its successors and their checks are done
    /// (OrderOfSolution.checkState and checkAction in LiveCheck.addNextState)
    Expanded,
}

/// Whether walking `node`'s ordered state literals `atom << 1 | positive` reaches `atom`
/// before any earlier literal evaluates false according to `bit` (`TBGraphNode.isConsistent`)
pub fn node_reaches(node: &[u32], atom: u32, bit: &impl Fn(u32) -> bool) -> bool {
    for &lit in node {
        let a = lit >> 1;
        if a == atom {
            return true;
        }
        if bit(a) != (lit & 1 != 0) {
            return false;
        }
    }
    false
}

impl LiveMeta {
    /// Whether the PROPERTIES need TLC's liveness checker, not only checks on the initial
    /// states and on each step. A request's `liveness` states the same of its model
    pub fn checks_temporal(&self) -> bool {
        self.on && (!self.checks.is_empty() || !self.solutions.is_empty() || !self.fair.is_empty())
    }

    /// Whether this model has any safety-temporal check (`fair` empty and at least one check
    /// has an accepting sink node) that TLC checks mid-BFS in `LiveCheck.addNextState`
    pub fn has_safety_temporal(&self) -> bool {
        self.fair.is_empty() && self.safety_sinks.iter().any(|&s| s != u32::MAX)
    }

    /// When TLC first evaluates the state atom of `code`, a live function's 1-based error
    /// code, on an initial state (`initial`) or another, given `bit` reading the atoms
    /// evaluated before it; `None` for no error
    pub fn atom_at(&self, code: u32, initial: bool, bit: impl Fn(u32) -> bool) -> Option<AtomAt> {
        let a = code.checked_sub(1)?;
        let in_tableau = self.solutions.iter().any(|&(_, _, init_nodes, nodes)| {
            let slice = if initial { &nodes[..init_nodes.min(nodes.len())] } else { nodes };
            slice.iter().any(|node| node_reaches(node, a, &bit))
        });
        Some(if in_tableau {
            AtomAt::Found
        } else if initial && self.init.iter().any(|&(_, k)| k == a) {
            AtomAt::Initial
        } else {
            AtomAt::Expanded
        })
    }
}

impl LiveMeta {
}

/// A liveness check as a generated model lists it: the property, the tableau's nodes as
/// (initial, literals, successors) and its acceptance sets
pub type LiveCheck = (&'static str, &'static [(bool, &'static [u32], &'static [u32])], &'static [&'static [u32]]);

/// The driver side of a generated module's `Sink`
pub trait GenSink<St> {
    fn generated(&mut self);
    fn emit(&mut self, s: &St);
    fn overflow(&mut self);
    /// A pruned successor failed a check TLC still makes on it, with this failure code, once
    /// for each time it is generated
    fn pruned(&mut self, code: u32);
    /// The place, among the expanded state's successors kept and pruned in Next's order, of
    /// the state the next `emit` takes; only a sink that orders failures by it records it
    fn ordinal(&mut self, _seq: u64) {}
}

pub(crate) use crate::check_order::{
    LevelStop, PrunedCheck as PrunedFail, SPEC_ERRORS, SafetyStop, StopReplay,
    check_post_init_stop as init_error, first_init_invariant_code as first_init_failure,
    init_fails_code as fails_initially,
};

/// Why a state failed the invariants, parsed from a nonzero `invariants_hold` code
pub type InvFailure = warpspec_abi::InvFailure<&'static str>;

/// Decodes a nonzero `invariants_hold` code against `meta`'s invariant names
pub fn parse_inv_failure_meta(meta: &'static SpecMeta, code: u32) -> Result<InvFailure> {
    InvFailure::decode(code, |i| meta.invariant_names.get(i).copied()).ok_or_else(|| {
        eyre!(
            "invariant code {code:#x} names none of {} invariants",
            meta.invariant_names.len()
        )
    })
}

/// Decodes a nonzero `invariants_hold` code against `P`'s invariant names
pub fn parse_inv_failure<P: Spec>(code: u32) -> Result<InvFailure> {
    parse_inv_failure_meta(P::meta(), code)
}

/// What the spec stopped a run on. Expanding the states at depth `d` finds all three at once:
/// a deadlock and an error computing a successor at depth `d`, and a failed invariant on a new
/// state at depth `d + 1`. A level reports one of them, in this order:
///
/// - a deadlock, the shortest counterexample. TLC reports whichever of a deadlock and a
///   failed invariant its queue reaches first, and its queue is in no order this search
///   shares, so neither choice matches TLC on every spec; the shallower failure is the one a
///   shortest trace leads to
/// - a failed invariant, before an overflow, because an overflow may be the state encoding's
///   own limit (a value past its inferred type), where TLC carries on and finds the invariant
/// - an overflow or an evaluation error computing a successor (TLC's exit 75)
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cause {
    /// A state Next generates no successor from, while the run checks deadlock
    Deadlock,
    /// A state failed an invariant: the level reports its lowest `invariants_hold` code, and
    /// `traced` replaces it with the code of the first failing state in TLC's order
    Invariant { code: u32, failure: InvFailure },
    /// Computing a successor gave a value outside the state encoding or raised an error
    Overflow,
}

impl Cause {
    /// The cause a level's error bits `err` stop the run with, `inv` naming the lowest failed
    /// invariant code; None when none of the spec's errors is set
    pub(crate) fn of<P: Spec>(err: u64, inv: u32) -> Result<Option<Self>> {
        crate::check_order::rank_safety_cause::<P>(err, inv)
    }

    fn bit(self) -> u64 {
        match self {
            Self::Deadlock => ERR_DEADLOCK,
            Self::Invariant { .. } => ERR_INVARIANT,
            Self::Overflow => ERR_ENCODING,
        }
    }

    /// The failure a trace leads to, narrowed to kept or pruned when the search already
    /// selected which raised the invariant failure
    fn target_for(self, raised_on: RaisedOn) -> trace::Target {
        match self {
            Self::Deadlock => trace::Target::Deadlock,
            Self::Invariant { code, .. } => match raised_on {
                RaisedOn::Pruned => trace::Target::PrunedInvariant(code),
                RaisedOn::Kept => trace::Target::KeptInvariant(code),
                RaisedOn::Initial | RaisedOn::Unknown => trace::Target::Invariant(code),
            },
            Self::Overflow => trace::Target::Overflow,
        }
    }
}

/// A run the spec stopped, maybe with capacity errors in the same level. Its trace, when one
/// was asked for, leads to the failure
#[derive(Debug)]
pub struct Stopped {
    pub cause: Cause,
    /// The level's error bits that are not the spec's, such as a full table, and an encoding
    /// overflow beside a failed invariant, whose successor might fail an invariant TLC checks
    /// first, so `warpspec check` settles it with a wider layout
    pub other: u64,
    pub trace: Option<trace::RenderOutcome>,
    /// Private path for the CLI to compare when public trace output is suppressed
    pub(crate) verification_trace: Option<Value>,
    /// The worker's numeric registers after a verified counterexample walk
    pub(crate) recovery_regs: Option<std::collections::BTreeMap<i64, i64>>,
    pub(crate) stack_prints: Vec<String>,
    /// How the successor that stopped an overflow failed, when no trace names it
    pub fault: Option<Failed>,
    /// What the run measured before it stopped, printed with the trace: a simulation's seed
    /// and counts, or the states a depth-first search counted, which TLC reports for it; a
    /// breadth-first search has no use for these once it stops
    pub summary: Option<Value>,
    /// Which state raised the invariant's evaluation error, which decides how TLC reports it
    pub raised_on: RaisedOn,
    /// When `raised_on` is `Pruned`, the failing pruned successor's TLA+ variable values and
    /// 1-based TLC level (`{"tla": ..., "level": ...}`) so `--explain-error` can classify the
    /// exact TLC error even when no trace is rendered or `--trace-limit` is passed
    pub pruned_state: Option<Value>,
    /// Why TLC fails rebuilding the counterexample trace's last step from the
    /// state before it action by action: TLC keeps its verdict, prints the states up to that
    /// one, then stops before postconditions and `-dumpTrace`
    pub rebuild: Option<TraceRebuild>,
    /// When Init's ordered walk stopped the run, the initial state (kept or pruned) that failed,
    /// so trace rendering builds its one-state trace directly without re-running the check under
    /// replay registers
    pub init_item: Option<crate::init_order::Item>,
    /// What TLC had counted where the error stopped the run, which it reports as its totals:
    /// inside Init, or past it in a search that keeps one worker's order
    pub cutoff: Option<Cutoff>,
    /// For an invariant's error on a kept successor, the code the one-worker search stopped
    /// on and what TLC's replay of the state it was expanding met there, which may decide
    /// the exit ([`warpspec_abi::check_order::later_invariant_error_exit`])
    pub(crate) replay: Option<(u32, crate::check_order::ReplaySeen)>,
    /// What TLC's liveness step on the state the search stopped expanding did to its
    /// `keepCallStack`: a cleared flag skips TLC's replay, so the error's recorded code gives
    /// the exit ([`warpspec_abi::check_order::KeepCallStack`])
    pub keep_call_stack: crate::check_order::KeepCallStack,
    /// With deadlock checking, the error computing a successor stopped the state's expansion
    /// before Next generated any successor, so TLC checked the state for a deadlock too, which
    /// prints nothing more but runs the POSTCONDITIONs over the trace to it
    pub then_deadlocked: bool,
}

/// What TLC had counted where an error stopped its breadth-first search
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cutoff {
    /// Inside Init, which never finished
    Init(crate::init_order::Cutoff),
    /// Past Init, at the failure a search in one worker's order met first
    Level(LevelCut),
}

impl Cutoff {
    /// The runner's `stopped_bfs`: TLC's totals at the stop
    pub fn stopped_bfs(self) -> Value {
        match self {
            Self::Init(c) => c.stopped_bfs(),
            Self::Level(c) => json!({"depth": c.depth, "generated": c.generated, "distinct": c.distinct, "queue": c.queue, "init": c.init, "init_generated": c.init_generated}),
        }
    }
}

/// TLC's totals where its one-worker search stops past Init: the states generated and distinct
/// up to the failing one, the ones still queued, and the depth of the last new state
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LevelCut {
    pub depth: u64,
    pub generated: u64,
    pub distinct: u64,
    pub queue: u64,
    pub init: u64,
    pub init_generated: u64,
}

/// The state that raised an invariant's evaluation error
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum RaisedOn {
    /// Not yet determined by the search; `traced` settles it independently of `--trace-limit`
    #[default]
    Unknown,
    /// A successor the search keeps, or a failure that is no evaluation error: TLC reports the
    /// invariant (exit 76)
    Kept,
    /// An initial state: TLC reports an error computing the initial states (exit 75)
    Initial,
    /// A successor CONSTRAINT or ACTION_CONSTRAINT prunes: TLC reports the invariant, then
    /// replays the parent state's Next to print the call stack (exit 14 / 255 / 75)
    Pruned,
}

impl RaisedOn {
    /// What a checker error naming the invariant's evaluation error ends with
    pub fn suffix(self) -> &'static str {
        match self {
            Self::Unknown | Self::Kept => "",
            Self::Initial => INIT_SUFFIX,
            Self::Pruned => PRUNED_SUFFIX,
        }
    }
}

impl Stopped {
    pub(crate) fn rendered(&self) -> Option<&trace::Rendered> {
        match &self.trace {
            Some(trace::RenderOutcome::Rendered(r)) => Some(r),
            Some(trace::RenderOutcome::Unprintable(_)) | None => None,
        }
    }
}

impl std::fmt::Display for Stopped {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let inv = match self.cause {
            Cause::Invariant { failure: failure @ InvFailure::EvalError(_), .. } => format!("{failure}{}", self.raised_on.suffix()),
            Cause::Invariant { failure, .. } => failure.to_string(),
            _ => String::new(),
        };
        f.write_str(&err_message(self.cause.bit() | self.other, &inv).unwrap_or_default())
    }
}

impl std::error::Error for Stopped {}

/// What a checker error naming a liveness atom starts with when evaluating the atom failed a
/// check of the state encoding, which TLC never raises, so a wider layout may hold it
pub const ATOM_OVERFLOW_PREFIX: &str = "encoding overflow in liveness atom ";

/// What a checker error naming an invariant's evaluation error ends with when an initial
/// state raised it
pub const INIT_SUFFIX: &str = " on an initial state";

/// What a checker error naming an invariant's evaluation error ends with when a successor
/// CONSTRAINT or ACTION_CONSTRAINT prunes raised it
pub const PRUNED_SUFFIX: &str = " on a pruned successor";

/// `check_err` for a generated model, naming the invariant `inv` codes when one failed. Every
/// error bit a level raised must be in `err`, as it picks the one `Cause` the level reports
/// and drops the spec's other errors, and a spec error stops the run as `Stopped`
pub(crate) fn check<P: Spec>(err: u64, inv: u32) -> Result<()> {
    match Cause::of::<P>(err, inv)? {
        Some(cause) => {
            let beside = if matches!(cause, Cause::Invariant { .. }) { err & ERR_ENCODING } else { 0 };
            // `traced` settles where TLC meets an invariant's failure
            let raised_on = if matches!(cause, Cause::Invariant { .. }) { RaisedOn::Unknown } else { RaisedOn::Kept };
            Err(Report::new(Stopped { cause, verification_trace: None, recovery_regs: None, stack_prints: Vec::new(), other: (err & !SPEC_ERRORS) | beside, trace: None, fault: None, summary: None, raised_on, pruned_state: None, rebuild: None, init_item: None, cutoff: None, replay: None, keep_call_stack: Default::default(), then_deadlocked: false }))
        }
        None => check_err(err),
    }
}

/// A level's expansion on one worker in TLC's order: where it stopped, or the next level
pub(crate) enum LevelRun<St> {
    Stopped(LevelStop),
    /// The level's new states in the order TLC's queue holds them, when the run keeps them,
    /// and the states it generated
    Done { next: Vec<St>, generated: u64 },
}

/// Expands `level`, the `width` states of depth `start.0` in the order of TLC's queue, on one
/// worker up to the first failure TLC meets there: a new successor or a successor the
/// CONSTRAINT prunes that fails an invariant, a successor that leaves the encoding or raises
/// TLC's error, or, with `deadlock`, a state with no successor. `start` is the depth and the
/// search's generated and distinct counts as the level started, and `new(fp)` whether a kept
/// successor's fingerprint was first found in this level. The level's new states are kept
/// when `keep`. `action_props` checks the `PROPERTY`'s `[][A]_v` conjuncts on each step too,
/// as TLC does where it checks them
fn run_level<P: Spec>(level: impl IntoIterator<Item = impl std::borrow::Borrow<P::St>>, width: u64, start: (u64, u64, u64), new: &dyn Fn(P::Fp) -> bool, keep: bool, deadlock: bool, action_props: bool) -> LevelRun<P::St> {
    let mut iter = level.into_iter().enumerate();
    let Some((first_i, first_s)) = iter.next() else {
        return LevelRun::Done { next: Vec::new(), generated: 0 };
    };
    let mut met = std::collections::HashSet::new();
    let mut step = crate::check_order::OrderedStep::<P, _, _, _>::new(
        crate::check_order::StepConfig { action_props, ..crate::check_order::StepConfig::safety_replay(deadlock, keep) },
        *first_s.borrow(),
        |fp| new(fp) && met.insert(fp),
        P::fp,
        |_, fp| fp,
    );
    for (i, item) in std::iter::once((first_i, first_s)).chain(iter) {
        let s = item.borrow();
        step.begin_state(*s, i as u32);
        let from = ExpandFrom::now::<P>();
        let n = P::successors(s, false, &mut step);
        step.finish_state(s, n, &from);
        if let Some(crate::check_order::OrderedStop::Safety(stop)) = step.stop {
            let (depth, generated, distinct) = start;
            let totals = step.totals_at_stop(depth, generated, distinct, width - 1 - i as u64);
            // the successors are at the level after the state's, TLC's levels counting Init as 1
            let replay = step.replay_seen(s, &from, depth + 1);
            return LevelRun::Stopped(LevelStop { stop, at: totals.into_progress_stop(start), replay });
        }
    }
    LevelRun::Done { next: step.next, generated: step.gen_all }
}

/// Distinct states past which `recount_from_init` gives up: it holds each one's fingerprint and a
/// level's states in memory, on one worker
const RECOUNT_STATES: u64 = 1 << 22;

/// Runs `replay`, which explores states the search already explored, as the search ran them
/// but with no effect, for a model with TLC's runtime operators: no print, and the registers
/// from `regs`, as the search had them where the replay starts, with the writes on so each
/// state reads what the search read there. A model that writes no register needs no `regs`.
/// Puts the effects and TLCGet("level") back as they were after
pub(crate) fn replay_quietly<P: Spec, R>(regs: Option<&std::collections::BTreeMap<i64, i64>>, replay: impl FnOnce() -> R) -> R {
    if P::meta().runtime.is_none() {
        return replay();
    }
    let level = crate::rt::level();
    let was = crate::rt::mute(crate::rt::Mute::All);
    if let Some(r) = regs {
        crate::rt::restore(r);
        crate::rt::mute(crate::rt::Mute::Prints);
    }
    let out = replay();
    crate::rt::mute(was);
    crate::rt::set_level(u64::try_from(level).unwrap_or(0));
    out
}

/// `replay` exploring the search's states again from Init, inside [`replay_quietly`]: a model
/// whose Init writes registers ([`init_writes_registers`]) starts from the registers Init
/// began with and writes them again on this thread alone as the replay passes each initial
/// state, so each check reads what TLC read there, and the search's registers and Init's
/// effects yet to do are as they were once it returns
fn from_init_quietly<P: Spec, R>(replay: impl FnOnce() -> R) -> R {
    replay_quietly::<P, _>(None, || {
        if init_writes_registers::<P>() {
            crate::rt::rehearse(|| {
                crate::rt::replay_from_init();
                replay()
            })
        } else {
            replay()
        }
    })
}

/// What TLC's replay meets where a search stopped on invariant code `code`, an error on a kept
/// successor, found by a one-worker search from Init in TLC's order through the replay, with
/// TLC's totals there, which count the states the replay keeps. `action_props` when the run
/// checks the `PROPERTY`'s `[][A]_v` conjuncts, which the replay checks on every step
pub(crate) fn replay_at<P: Spec>(code: u32, deadlock: bool, action_props: bool) -> (crate::check_order::ReplaySeen, Option<crate::progress::Stop>) {
    use crate::check_order::ReplaySeen;
    if writes_registers::<P>() {
        return (ReplaySeen::Unknown("the model writes TLC's registers or draws as it searches, so warpspec cannot search it again from Init to replay the step"), None);
    }
    match from_init_quietly::<P, _>(|| recount_from_init::<P>(deadlock, action_props)) {
        StopReplay::Found(LevelStop { stop: SafetyStop::Invariant(c), at, replay: Some(r) }) if c == code => (r, Some(at)),
        StopReplay::TooLarge => (ReplaySeen::Unknown("the state it replays is past the one-worker search's limit"), None),
        _ => (ReplaySeen::Unknown("a one-worker search in TLC's order does not stop where the run did"), None),
    }
}

/// [`recount_from_init`] once its effects are off, setting TLCGet("level") as the search does
fn recount_from_init<P: Spec>(deadlock: bool, action_props: bool) -> StopReplay {
    let mut seen = std::collections::HashSet::new();
    let mut cur = Vec::new();
    crate::rt::set_level(0);
    let init = P::init();
    // Init's states in TLC's order, doing what Init wrote before each as TLC did; a pruned one
    // that fails a check is the failure `first_failure` stops at first
    for (_, item) in crate::init_order::replay::<P>(warpspec_abi::check_order::CheckMode::Bfs) {
        let crate::init_order::Item::Kept(i) = item else { continue };
        let s = &init[i];
        if seen.insert(P::fp(s)) {
            if P::invariants_hold(s) != 0 {
                return StopReplay::NoFailure;
            }
            cur.push(*s);
        }
    }
    // the levels read the registers Init left once its states were checked
    crate::rt::start_rest();
    let (mut depth, mut generated) = (0, P::meta().init_generated);
    while !cur.is_empty() {
        if seen.len() as u64 > RECOUNT_STATES {
            return StopReplay::TooLarge;
        }
        depth += 1;
        crate::rt::set_level(depth);
        let start = (depth, generated, seen.len() as u64);
        match run_level::<P>(&cur, cur.len() as u64, start, &|fp| !seen.contains(&fp), true, deadlock, action_props) {
            LevelRun::Stopped(s) => return StopReplay::Found(s),
            LevelRun::Done { next, generated: g } => {
                generated += g;
                seen.extend(next.iter().map(P::fp));
                cur = next;
            }
        }
    }
    StopReplay::NoFailure
}

/// [`check`] for a failure found by Init's ordered walk, preserving the failing initial state
/// so trace rendering decodes it directly even when Init halted after writing registers
pub(crate) fn check_init<P: Spec>(stop: crate::init_order::Stop<crate::init_order::Safety>) -> Result<()> {
    check_init_with::<P>(stop, None)
}

/// [`check_init`] for a failure TLC counted `cutoff` at, or, without one, what the walk that
/// stopped there counted ([`crate::init_order::Stop::cutoff`])
pub(crate) fn check_init_with<P: Spec>(stop: crate::init_order::Stop<crate::init_order::Safety>, cutoff: Option<crate::init_order::Cutoff>) -> Result<()> {
    match Cause::of::<P>(stop.fail.err, stop.fail.inv)? {
        Some(cause) => {
            // TLC reports its totals after an error inside Init, but none after a false
            // invariant there
            let cutoff = (!matches!(cause, Cause::Invariant { failure: InvFailure::Violated(_), .. })).then(|| cutoff.unwrap_or_else(|| stop.cutoff::<P>()));
            let beside = if matches!(cause, Cause::Invariant { .. }) { stop.fail.err & ERR_ENCODING } else { 0 };
            Err(Report::new(Stopped {
                cause,
                other: (stop.fail.err & !SPEC_ERRORS) | beside,
                verification_trace: None, recovery_regs: None, stack_prints: Vec::new(),
                trace: None,
                fault: None,
                summary: None,
                raised_on: RaisedOn::Initial,
                pruned_state: None,
                rebuild: None,
                init_item: Some(stop.item),
                cutoff: cutoff.map(Cutoff::Init),
                replay: None,
                keep_call_stack: Default::default(),
                then_deadlocked: false,
            }))
        }
        None => check_err(stop.fail.err),
    }
}

/// `err` with its deadlock bit cleared unless the run checks deadlock: the kernels and the
/// spilling search find deadlocks as the cfg says, and `--no-deadlock` drops them here
pub(crate) fn mask_deadlock(err: u64, deadlock: bool) -> u64 {
    if deadlock { err } else { err & !ERR_DEADLOCK }
}

/// The checker error of a run that stops where TLC fails to evaluate the VIEW of an initial
/// state (TLC's exit 75), told apart from an overflow computing a successor
pub const INIT_VIEW_ERROR: &str = "error evaluating the cfg's VIEW on an initial state";

/// How the checker error of a run that stops where a later branch of Init raises TLC's error
/// starts (TLC's exit 75); the generator's words for the error follow it
pub const INIT_EVAL_ERROR: &str = "Evaluating Init failed";

/// Where TLC stops computing the initial states, after the last of `init()`
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InitStop {
    /// Evaluating the cfg's VIEW of the next initial state fails
    View,
    /// The next branch of Init raises TLC's error, worded as the run reports it (starting
    /// [`INIT_EVAL_ERROR`])
    Eval(&'static str),
    /// The generator raised a classified fault that a streamed claim can replay
    Generation { message: &'static str, fault: InitGeneration },
    /// Evaluating a CONSTRAINT on the next initial state raises TLC's error, worded as the run
    /// reports it (starting [`INIT_EVAL_ERROR`]); unlike `Eval`, TLC's `-dfid` and `-simulate`
    /// check earlier initial states before stopping on it
    Constraint(&'static str),
}

impl InitStop {
    /// Parses the module's stop fields, distinguishing a replayable fault from a diagnostic alone
    pub const fn of(view: bool, eval: &'static str, constraint: &'static str, generation: Option<InitGeneration>) -> Option<Self> {
        if view {
            Some(Self::View)
        } else if let Some(fault) = generation {
            Some(Self::Generation { message: eval, fault })
        } else if !eval.is_empty() {
            Some(Self::Eval(eval))
        } else if !constraint.is_empty() {
            Some(Self::Constraint(constraint))
        } else {
            None
        }
    }
}

/// An error evaluating a later branch of Init or the cfg's VIEW on an initial state, carrying
/// the generated/distinct totals TLC had counted when it stopped
#[derive(Debug)]
pub struct InitError {
    pub stop: InitStop,
    pub cutoff: crate::init_order::Cutoff,
}

impl std::fmt::Display for InitError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self.stop {
            InitStop::View => write!(f, "checker error: {INIT_VIEW_ERROR}"),
            InitStop::Generation { message: m, .. } | InitStop::Eval(m) | InitStop::Constraint(m) => write!(f, "checker error: {m}"),
        }
    }
}

impl std::error::Error for InitError {}

/// Whether and how a run that stops on the spec looks for its counterexample
#[derive(clap::Args, Clone, Copy)]
pub struct TraceArgs {
    /// Print the shortest counterexample trace when an invariant fails, a state deadlocks or
    /// computing a successor overflows (the default): the model is explored again on the CPU,
    /// up to the failing depth
    #[arg(long, overrides_with = "no_trace")]
    pub trace: bool,
    /// Print no counterexample trace
    #[arg(long, overrides_with = "trace")]
    pub no_trace: bool,
    /// The most states the trace search may keep
    #[arg(long, default_value_t = 1 << 26)]
    pub trace_limit: u64,
    /// TLC's `-maxSetSize`, the most successors one action may generate as TLC rebuilds a
    /// trace step (its `StateVec` cap)
    #[arg(long, default_value_t = TLC_MAX_SET_SIZE, value_parser = clap::value_parser!(u64).range(1..))]
    pub max_set_size: u64,
    /// A postcondition or trace dump observes the worker counterexample
    #[arg(long)]
    pub counterexample: bool,
}

/// TLC's default `-maxSetSize`
pub const TLC_MAX_SET_SIZE: u64 = 1_000_000;

/// Whether the model writes TLC's registers or draws with RandomElement as it searches,
/// which ties each check to the order TLC makes it in and the search to one worker
pub(crate) fn writes_registers<P: Spec>() -> bool {
    P::meta().runtime.is_some_and(|r| r.one_worker)
}

/// Whether Init itself, past what startup set, writes TLC's registers, which TLC does as it
/// generates each initial state, so a check of one reads what Init wrote up to it
pub(crate) fn init_writes_registers<P: Spec>() -> bool {
    P::meta().runtime.is_some_and(|r| crate::rt::init_writes(r.recovery.map_or(0, |e| e.seeds)))
}

/// Whether exploring the search's states again must start from the registers Init began with
/// and write them again as TLC did, on one worker: the model writes registers as it searches
/// ([`writes_registers`]), or Init does ([`init_writes_registers`])
pub(crate) fn replays_registers<P: Spec>() -> bool {
    writes_registers::<P>() || init_writes_registers::<P>()
}

/// Why a search that does not run TLC's runtime operators refuses a model that calls them
pub(crate) const RUNTIME_OPERATORS: &str = "the model calls TLC's TLCGet, TLCSet, Print or PrintT as it explores states";

/// Why a search that checks out of TLC's order refuses a model that writes registers or draws
/// as it searches
pub(crate) const WRITES_REGISTERS: &str = "the model writes TLC's registers with TLCSet or draws with RandomElement as it searches, so each successor's CONSTRAINT and invariants must be checked as Next generates it";

/// When a search does what the ASSUMEs set and Init printed and set ([`rt_begin`])
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum InitEffects {
    /// All of it before the search, for one that checks out of TLC's order
    Upfront,
    /// Each as it checks Init's states in TLC's order ([`crate::init_order`]), which does the
    /// rest and records the registers once Init is checked
    InOrder,
    /// Init's own before the search, and the CONSTRAINT's on each initial state as the search
    /// checks that state, which does the rest once Init is checked, as TLC's `-dfid` and
    /// `-simulate` compute all of Init before they check a state
    InitFirst,
}

/// Readies the checker's runtime (`crate::rt`) for a model that calls it, before its search:
/// keeps what the ASSUMEs set and Init printed and set, and does it as `fx` says, and gives
/// the workers the search runs on, one when the model writes TLC's registers or draws with
/// RandomElement as it searches, as every state's expansion shares the registers and the
/// random stream
pub(crate) fn rt_begin<P: Spec>(threads: usize, fx: InitEffects) -> Result<usize> {
    let Some(rt) = P::meta().runtime else {
        return Ok(threads);
    };
    crate::rt::set_level(0);
    // a run in the same process, as the host API's tests make, starts with no register set
    crate::rt::begin();
    crate::rt::set_init_in_order(matches!(fx, InitEffects::InOrder));
    crate::rt::record_start(rt.start);
    match fx {
        InitEffects::InOrder => {}
        InitEffects::InitFirst => crate::rt::start_init_own(),
        InitEffects::Upfront => {
            crate::rt::start_rest();
            crate::rt::started();
        }
    }
    if rt.one_worker && threads > 1 {
        eprintln!("note: the model writes TLC's registers with TLCSet or draws with RandomElement as it searches, so the search runs on one worker, as TLC's does");
        return Ok(1);
    }
    Ok(threads)
}

/// `f` on the thread count it may use, as the search's states are explored again to find a
/// trace: nothing prints a second time, and every exploration starts where the search did,
/// with `TLCGet("level")` at the initial states' and a model whose search or Init writes
/// registers ([`replays_registers`]) from the registers Init began with, in its order on one
/// worker, so each state reads the registers the search read there. The original registers
/// are restored before TLC recovery runs
pub(crate) fn exploring_again<P: Spec, T>(threads: usize, f: impl FnOnce(usize) -> T) -> T {
    if replays_registers::<P>() {
        return crate::rt::rehearse(|| {
            crate::rt::set_thread_level(None);
            crate::rt::set_level(0);
            crate::rt::replay_from_init();
            f(1)
        });
    }
    let was = crate::rt::mute(crate::rt::Mute::All);
    crate::rt::set_thread_level(None);
    crate::rt::set_level(0);
    let r = f(threads);
    crate::rt::mute(was);
    r
}

/// Rebuilds a step of an existing path without walking Init. The first expansion reads
/// the registers Init left, and any later snapshot belongs to the path itself
pub(crate) fn after_init<P: Spec, T>(f: impl FnOnce() -> T) -> T {
    crate::rt::rehearse(|| {
        if replays_registers::<P>() {
            crate::rt::replay_from_start();
        } else {
            crate::rt::mute(crate::rt::Mute::All);
        }
        f()
    })
}

/// Whether a stop on a failed invariant must explore again for the first failure TLC meets:
/// a level reports the lowest code it saw, which is TLC's first only where the model fails
/// with one code and no pruned state is checked
pub(crate) fn settles_first_failure<P: Spec>(checks: trace::PrunedChecks) -> bool {
    warpspec_abi::check_order::invariant_needs_order(P::meta().inv_one_code, checks == trace::PrunedChecks::Checked && P::meta().pruned_checks)
}

/// What the trace step needs to place TLC's replay where an invariant raised on a kept
/// successor: whether the run checks deadlock and the `PROPERTY`'s `[][A]_v` conjuncts
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct ReplayArgs {
    pub storage: warpspec_abi::trace_recovery::StorageMode,
    pub deadlock: bool,
    pub action_props: bool,
}

impl ReplayArgs {
    /// The run's, from its arguments
    pub(crate) fn of<P: Spec>(args: &GenArgs) -> Self {
        Self { storage: warpspec_abi::trace_recovery::StorageMode::Exact, deadlock: args.deadlock::<P>(), action_props: !args.skip_liveness && P::meta().live.on && !P::meta().live.action.is_empty() }
    }
}

/// `res` with a counterexample trace attached when the run stopped on the spec
pub(crate) fn traced<P: Spec>(
    res: Result<Value>,
    t: TraceArgs,
    checks: trace::PrunedChecks,
    threads: usize,
    replay: ReplayArgs,
) -> Result<Value> {
    let e = match res {
        Err(e) if e.is::<Stopped>() => e,
        other => return other,
    };
    // the search has stopped, and what follows only explains how: no progress report shows it
    // running while its states are explored again
    crate::progress::pause();
    let mut stop = e.downcast::<Stopped>()?;
    // an overflow beside an invariant leaves the first failure unsettled. The CLI must
    // widen or stop before a trace can be attributed to that invariant
    if stop.other & ERR_ENCODING != 0 {
        return Err(Report::new(stop));
    }
    // the level reports the lowest invariant code it saw, not where it was raised; TLC
    // stops at the first state in its order that fails any invariant, which decides the
    // invariant, how TLC reports it and its exit code
    // a failure Init's ordered walk found is already TLC's first ([`check_init`])
    let mut settled_path = None;
    if stop.init_item.is_none() && matches!(stop.cause, Cause::Invariant { .. }) {
        let settled = if settles_first_failure::<P>(checks) {
            // the path to the failure is kept as it is settled, so no third search finds it
            let limit = (!t.no_trace).then_some(t.trace_limit);
            exploring_again::<P, _>(threads, |threads| trace::first_inv_event::<P>(checks, threads, limit))?
        } else {
            None
        };
        match settled {
            Some(trace::Settled { first, path }) => {
                let code = first.code();
                stop.cause = Cause::Invariant { code, failure: parse_inv_failure::<P>(code)? };
                (stop.raised_on, stop.pruned_state) = match first {
                    trace::FirstInv::Initial(_) => (RaisedOn::Initial, None),
                    trace::FirstInv::Kept(_) => (RaisedOn::Kept, None),
                    trace::FirstInv::Pruned { code, parent, level } => {
                        (RaisedOn::Pruned, after_init::<P, _>(|| trace::pruned_state_tla::<P>(&parent, code, level)))
                    }
                };
                settled_path = path;
            }
            // one failure code, on a kept successor: the search's own is TLC's first; or the
            // search found a failure the search in TLC's order never meets, as where several
            // workers keep other states of a VIEW: its own stands
            None if stop.raised_on == RaisedOn::Unknown => stop.raised_on = RaisedOn::Kept,
            None => {}
        }
    }
    // TLC expands the state again where an invariant raised on a kept successor, and the
    // first error that replay throws gives the exit; a breadth-first stop no one-worker search
    // placed is placed now, with TLC's totals there, which count the states the replay keeps.
    // Where its liveness step on the state raised first there is no replay, and the totals
    // stand at the stop
    if stop.raised_on == RaisedOn::Kept
        && stop.keep_call_stack == crate::check_order::KeepCallStack::Kept
        && let Cause::Invariant { code, failure: InvFailure::EvalError(_) } = stop.cause
        && !matches!(&stop.replay, Some((c, _)) if *c == code)
    {
        let (seen, at) = exploring_again::<P, _>(threads, |_| replay_at::<P>(code, replay.deadlock, replay.action_props));
        if let Some(at) = at {
            crate::progress::stopped(Some(at));
            if crate::progress::stop_placed() {
                stop.cutoff = None;
                // totals the diagnostics took at the stop came before the replay kept its states
                if let Some(summary) = stop.summary.as_mut()
                    && matches!(warpspec_abi::wire::cutoff(summary), Ok(Some(Ok(_))))
                    && let Some(placed) = crate::progress::last_level()
                {
                    summary["stopped_bfs"] = placed;
                }
            }
        }
        stop.replay = Some((code, seen));
    }
    let inv = match stop.cause {
        Cause::Invariant { failure, .. } => Some(failure),
        _ => None,
    };
    {
        use warpspec_abi::trace_recovery::TraceEmission;
        let budget = trace::recovery_limit::<P>(t.trace_limit);
        let limit = if t.no_trace { budget } else { t.trace_limit };
        let found = if let Some(path) = settled_path {
            path
        } else if let Some(item) = stop.init_item
            && matches!(stop.cause, Cause::Invariant { .. })
        {
            Ok(match item {
                crate::init_order::Item::Kept(i) => trace::Path {
                    target: stop.cause.target_for(stop.raised_on),
                    states: vec![P::init()[i]],
                    slots: Vec::new(),
                    end: Some(0),
                    expansion: ExpandFrom::default(),
                    pruned: None,
                    recover: Vec::new(),
                },
                crate::init_order::Item::Pruned(j) => trace::pruned_init(stop.cause.target_for(stop.raised_on), j),
            })
        } else {
            exploring_again::<P, _>(threads, |threads| {
                trace::reconstruct::<P>(stop.cause.target_for(stop.raised_on), checks, threads, limit)
            })
        };
        let retry =
            found.as_ref().is_err_and(|e| matches!(e.downcast_ref::<trace::SearchFailure>(), Some(trace::SearchFailure::Limit(_))));
        let evidence = if retry && limit < budget {
            exploring_again::<P, _>(threads, |n| {
                trace::reconstruct::<P>(stop.cause.target_for(stop.raised_on), checks, n, budget)
            })
        } else {
            found
        };
        match evidence {
            Ok(p) => {
                if let (Cause::Overflow, true, Some(last)) = (&stop.cause, replay.deadlock, p.states.last()) {
                    stop.then_deadlocked = p.expansion.again(|| trace::raised_before_any_successor::<P>(last, p.states.len()));
                }
                let emission = trace::bfs_emission::<P>(&p, inv, t, checks, &mut stop, replay.storage, retry || t.trace_limit == 0);
                if t.counterexample && writes_registers::<P>() && !matches!(emission, TraceEmission::StopUnresolved(_)) {
                    stop.recovery_regs = Some(crate::rt::snapshot());
                }
                match emission {
                    TraceEmission::StopUnresolved(reason) => return Err(crate::HostStop::unresolved_recovery(reason).into()),
                    TraceEmission::Suppressed => {}
                    TraceEmission::LimitNotice => {
                        eprintln!("no counterexample trace: the trace search passed --trace-limit ({})", t.trace_limit)
                    }
                    TraceEmission::Print { .. } => stop.trace = Some(trace::render::<P>(&p, inv, checks).map_err(trace::unsupported)?),
                }
            }
            Err(e) => {
                return Err(trace::unsupported(e).into());
            }
        }
    }
    // the exit code tells a false Assert and an evaluation error from an overflow, so a run
    // without the trace that names one still finds how it failed, and whether Next raised
    // before generating any successor (which runs the POSTCONDITIONs with deadlock checking)
    if stop.rendered().is_none() && matches!(stop.cause, Cause::Overflow) {
        let (fault, then_deadlocked) = exploring_again::<P, _>(threads, |threads| {
            trace::overflow_stop::<P>(threads, checks, replay.deadlock)
        });
        stop.fault = fault;
        stop.then_deadlocked |= then_deadlocked;
    }

    Err(Report::new(stop))
}

/// Forwards a generated module's `Sink` calls to a `GenSink`
pub struct Adapter<'a, K>(pub &'a mut K);

/// Forwards a generated module's `trace::Visit` calls to a `trace::Builder`
pub struct Visitor(pub trace::Builder);

/// The outcome of a generated decoder, including the unit return of packed fixtures
pub trait DecodeStatus {
    /// Fail before the builder can mistake a decode error for an unprintable value
    fn check(self) -> Result<()>;
}

impl DecodeStatus for () {
    fn check(self) -> Result<()> { Ok(()) }
}

impl<E: std::error::Error + Send + Sync + 'static> DecodeStatus for Result<(), E> {
    fn check(self) -> Result<()> {
        self.map_err(Report::new)
    }
}

impl Visitor {
    /// Build one trace value only after its decoder succeeds
    pub fn decode<S: DecodeStatus>(decode: impl FnOnce(&mut Self) -> S) -> Result<trace::Val> {
        let mut visitor = Self(trace::Builder::default());
        decode(&mut visitor).check()?;
        visitor.0.finish()
    }
}

/// A computation over one generated model, which a [`Registry`] runs with the model's type
pub trait WithModel {
    type Out;
    fn run<P: Spec>(self) -> Self::Out;
}

pub use warpspec_abi::wire::claim::{Fault as InitGeneration, UnkeyedInit};

/// The generated models a runner compiles in, which [`models!`] lists
pub trait Registry {
    /// The models' names, as `--model` takes them
    const NAMES: &'static [&'static str];
    /// Runs `f` with the model named `name`
    fn with<F: WithModel>(name: &str, f: F) -> Result<F::Out>;
}

/// The error for a `--model` that names none of `names`
pub fn unknown_model(name: &str, names: &[&str]) -> Report {
    eyre!("unknown generated model {name}; have {}", names.join(", "))
}

/// The generated module `$name`'s `SYMMETRY`, or false when it has none: an older generator
/// (`WARPSPEC_GEN`) writes no `SYMMETRY`, and its model must still build. A glob import in
/// the inner block shadows the outer default only when the module has the constant
#[doc(hidden)]
#[macro_export]
macro_rules! symmetry_of {
    ($name:ident) => {{
        #[allow(dead_code)]
        const SYMMETRY: bool = false;
        {
            #[allow(unused_imports)]
            use $name::*;
            SYMMETRY
        }
    }};
}

/// Where generated module `$name`'s Init stops ([`InitStop`]): an older generator writes no
/// `INIT_EVAL_ERROR`, and its model must still build. A glob import in the inner block shadows
/// the outer default only when the module has the constant
#[doc(hidden)]
#[macro_export]
macro_rules! init_stop_of {
    ($name:ident) => {{
        #[allow(dead_code)]
        const INIT_EVAL_ERROR: &str = "";
        #[allow(dead_code)]
        const INIT_CONSTRAINT_ERROR: &str = "";
        #[allow(dead_code)]
        const INIT_GENERATION: Option<$crate::generated::InitGeneration> = None;
        {
            #[allow(unused_imports)]
            use $name::*;
            $crate::generated::InitStop::of($name::INIT_ERROR, INIT_EVAL_ERROR, INIT_CONSTRAINT_ERROR, INIT_GENERATION)
        }
    }};
}

/// The `DENSE_KEY_BITS` of generated module `$name`, 0 when it has none: the generator writes
/// it only for a model whose one word is its own key, and the inner block shadows the outer
/// default only when the module has the constant
#[doc(hidden)]
#[macro_export]
macro_rules! dense_key_bits_of {
    ($name:ident) => {{
        #[allow(dead_code)]
        const DENSE_KEY_BITS: u32 = 0;
        {
            #[allow(unused_imports)]
            use $name::*;
            DENSE_KEY_BITS
        }
    }};
}

/// The [`InternHooks`] of generated module `$name`, None unless it defines `INTERN_HOOKS`:
/// the inner block shadows the outer default only when the module has the constant
#[doc(hidden)]
#[macro_export]
macro_rules! intern_of {
    ($name:ident) => {{
        #[allow(dead_code)]
        const INTERN_HOOKS: Option<(
            fn() -> Vec<u8>,
            fn(&[u8]) -> Result<(), String>,
            fn() -> Option<::warpspec_intern::Unanswered>,
        )> = None;
        {
            #[allow(unused_imports)]
            use $name::*;
            const HOOKS: Option<(
                fn() -> Vec<u8>,
                fn(&[u8]) -> Result<(), String>,
                fn() -> Option<::warpspec_intern::Unanswered>,
            )> = INTERN_HOOKS;
            fn read_unanswered() -> Option<$crate::generated::ArenaUnanswered> {
                let (_, _, unanswered) = HOOKS?;
                unanswered().as_ref().map($crate::generated::ArenaUnanswered::from_intern)
            }
            match HOOKS {
                Some((export, install, _)) => Some($crate::generated::InternHooks {
                    export,
                    install,
                    unanswered: read_unanswered,
                }),
                None => None,
            }
        }
    }};
}

/// Compiles each listed generated module (`name => "path/to/model.rs"`, the path relative
/// to the invoking file) as `pub mod name`, implements [`Spec`] for its `Params`, and
/// defines `pub struct Models`, the [`Registry`] of them all. A model that runs TLC's
/// runtime operators is listed with `[runtime]` after its path, and reaches the runtime
/// (`crate::rt`) as `super::ws_rt`. A model listed as `name as "label" => ...` answers to
/// `label` instead of `name`, in [`SpecMeta::name`] and the registry, so a runner can list
/// it under the name a claim request gives it. Only this package's binary invokes it, since
/// it reads this package's `lean` feature
#[macro_export]
macro_rules! models {
    ($($name:ident $(as $label:literal)? => $path:literal $([$rt:ident])?),* $(,)?) => {
        #[allow(unused_imports)]
        use $crate::rt as ws_rt;

        $(
            #[path = $path]
            pub mod $name;

            impl<K: $crate::generated::GenSink<$name::State>> $name::Sink for $crate::generated::Adapter<'_, K> {
                const PRUNED: bool = true;

                fn generated(&mut self) {
                    self.0.generated();
                }

                fn emit(&mut self, s: &$name::State) {
                    self.0.emit(s);
                }

                fn overflow(&mut self) {
                    self.0.overflow();
                }

                fn pruned(&mut self, code: u32) {
                    self.0.pruned(code);
                }
            }

            impl $name::trace::Visit for $crate::generated::Visitor {
                fn int(&mut self, v: i64) {
                    self.0.int(v);
                }

                fn boolean(&mut self, v: bool) {
                    self.0.boolean(v);
                }

                fn string(&mut self, s: &'static str) {
                    self.0.string(s);
                }

                fn model_value(&mut self, name: &'static str) {
                    self.0.model_value(name);
                }

                fn open(&mut self, k: $name::trace::Kind) {
                    self.0.open(match k {
                        $name::trace::Kind::Set => $crate::trace::Kind::Set,
                        $name::trace::Kind::Seq => $crate::trace::Kind::Seq,
                        $name::trace::Kind::Rec => $crate::trace::Kind::Rec,
                        $name::trace::Kind::Fun => $crate::trace::Kind::Fun,
                    });
                }

                fn field(&mut self, name: &'static str) {
                    self.0.field(name);
                }

                fn close(&mut self) {
                    self.0.close();
                }
            }

            impl $crate::generated::Spec for $name::Params {
                const W: usize = $name::W;
                const LIVE: bool = $name::live::ON;
                type St = $name::State;

                fn meta() -> &'static $crate::generated::SpecMeta {
                    static META: $crate::generated::SpecMeta = $crate::generated::SpecMeta {
                        name: $crate::__model_name!($name $($label)?),
                        code: $crate::generated::ModelCode::Generated(include_bytes!($path)),
                        check_deadlock: $name::CHECK_DEADLOCK,
                        symmetry: $crate::symmetry_of!($name),
                        init_generated: $name::INIT_GENERATED,
                        init_error: $crate::init_stop_of!($name),
                        view: $name::VIEW,
                        invariant_names: $name::INVARIANT_NAMES,
                        inv_one_code: $name::INV_ONE_CODE,
                        dense_key_bits: $crate::dense_key_bits_of!($name),
                        var_names: $name::VAR_NAMES,
                        slot_names: $name::SLOT_NAMES,
                        tlc_action_ids: {
                            #[allow(dead_code)]
                            const TLC_ACTION_IDS: &[u32] = &[];
                            {
                                #[allow(unused_imports)]
                                use $name::*;
                                TLC_ACTION_IDS
                            }
                        },
                        init_pruned: $name::INIT_PRUNED,
                        init_replay: $crate::generated::InitReplay::Indexed($name::INIT_AT),
                        pruned_checks: $name::HAS_PRUNED_CHECKS,
                        live: $crate::generated::LiveMeta {
                            on: $name::live::ON,
                            state_atoms: $name::live::STATE_ATOMS,
                            step_atoms: $name::live::STEP_ATOMS,
                            atom_names: $name::live::ATOM_NAMES,
                            fair: $name::live::FAIR,
                            init: $name::live::INIT,
                            action: $name::live::ACTION,
                            checks: $name::live::CHECKS,
                            tableau: Some($name::live::TABLEAU_ATOMS),
                            solutions: $name::live::SOLUTIONS,
                            safety_sinks: $name::live::SAFETY_SINKS,
                        },
                        intern: $crate::intern_of!($name),
                        runtime: $crate::__runtime_meta!($name $($rt)?),
                        labels_each_copy: true,
                    };
                    &META
                }

                fn init() -> &'static [Self::St] {
                    static ONCE: std::sync::OnceLock<Vec<$name::State>> = std::sync::OnceLock::new();
                    $crate::generated::InitTable::states(&$name::INIT, &ONCE)
                }

                fn unkeyed_init() -> Vec<$crate::generated::UnkeyedInit> {
                    #[allow(dead_code)]
                    const UNKEYED_INIT: fn() -> Vec<$crate::generated::UnkeyedInit> = Vec::new;
                    {
                        #[allow(unused_imports)]
                        use $name::*;
                        UNKEYED_INIT()
                    }
                }

                fn load(w: &[u64]) -> Self::St {
                    assert!(w.len() >= $name::W, "a state takes {} words", $name::W);
                    // SAFETY: w holds at least W words, as asserted
                    unsafe { $name::load(w.as_ptr()) }
                }

                fn successors<K: $crate::generated::GenSink<Self::St>>(s: &Self::St, inline: bool, sink: &mut K) -> u32 {
                    let mut a = $crate::generated::Adapter(sink);
                    // the lean feature leaves out the ablation, a second copy of every action;
                    // the cfg is the invoking crate's, which is this package's runner
                    #[cfg(not(feature = "lean"))]
                    if inline {
                        return $name::successors_inline(s, &$name::Params, &mut a);
                    }
                    let _ = inline;
                    $name::successors(s, &$name::Params, &mut a)
                }

                fn invariants_hold(s: &Self::St) -> u32 {
                    $name::invariants_hold(s, &$name::Params)
                }

                fn invariant_failures(s: &Self::St, f: &mut dyn FnMut(u32)) {
                    for k in 1..=$name::INVARIANT_NAMES.len() as u32 {
                        let code = $name::invariant_failed(s, &$name::Params, k);
                        if code != 0 {
                            f(code);
                        }
                        // TLC stops on an invariant it fails to evaluate, so no later one is
                        // checked to outrank that error
                        if code & ($name::INV_EVAL_ERROR | $name::INV_OVERFLOW) != 0 {
                            return;
                        }
                    }
                }

                fn fingerprint(s: &Self::St) -> u64 {
                    $name::fingerprint(s)
                }

                fn fingerprint_hi(s: &Self::St) -> u64 {
                    $name::fingerprint_hi(s)
                }

                type Fp = u64;

                #[inline(always)]
                fn fp(s: &Self::St) -> u64 {
                    $name::fingerprint(s)
                }

                fn narrow<V: $crate::generated::Narrow<Self>>(v: V) -> Option<V::Out> {
                    Some(v.run())
                }

                fn decode_var(s: &Self::St, i: usize) -> $crate::ModelResult<$crate::trace::Val> {
                    $crate::generated::Visitor::decode(|v| $name::trace::var(s, i, v))
                }

                fn fmt_var(s: &Self::St, i: usize, out: &mut String) -> $crate::ModelResult<()> {
                    Ok($name::trace::fmt_var(s, i, out)?)
                }

                fn ordered_builds(
                    s: &Self::St,
                    visit: &mut dyn FnMut($crate::generated::OrderedBuild<'_, Self::St>) -> bool,
                ) -> $crate::generated::OrderedWalk {
                    struct Builds<'a> {
                        visit: &'a mut dyn FnMut($crate::generated::OrderedBuild<'_, $name::State>) -> bool,
                        end: Option<$crate::generated::OrderedWalk>,
                    }
                    impl Builds<'_> {
                        fn malformed(&mut self) -> bool {
                            self.end = Some($crate::generated::OrderedWalk::Malformed);
                            true
                        }
                    }
                    // the ordered walk reports every build as a build event and nothing else
                    impl $name::TraceSink for Builds<'_> {
                        fn trace_kept(&mut self, _: u32, _: u32, _: &$name::State) -> bool {
                            self.malformed()
                        }
                        fn trace_pruned(&mut self, _: u32, _: u32, _: &[u64]) -> bool {
                            self.malformed()
                        }
                        fn trace_overflow(&mut self, _: u32, _: u64, _: bool, _: &[u64]) -> bool {
                            self.malformed()
                        }
                        fn trace_build(&mut self, slot: u32, copies: u32, outcome: u32, code: u32, site: u64, cursor: &[u64], state: &$name::State) -> bool {
                            if copies == 0 {
                                return self.malformed();
                            }
                            match $crate::generated::BuildOutcome::of_event(outcome, code, site) {
                                Some(outcome) => (self.visit)($crate::generated::OrderedBuild { slot, copies, cursor, outcome, state }),
                                None => self.malformed(),
                            }
                        }
                    }
                    impl $crate::generated::MissingOrderedWalk<$name::State> for Builds<'_> {
                        // the full walk names every build of a model without family cursors
                        // only when it reports no pruned or failed build
                        fn without_walk(&mut self, s: &$name::State) -> u32 {
                            struct Kept<'b, 'a>(&'b mut Builds<'a>);
                            impl $name::TraceSink for Kept<'_, '_> {
                                fn trace_kept(&mut self, slot: u32, copies: u32, state: &$name::State) -> bool {
                                    if copies == 0 {
                                        return self.0.malformed();
                                    }
                                    let outcome = $crate::generated::BuildOutcome::Kept;
                                    (self.0.visit)($crate::generated::OrderedBuild { slot, copies, cursor: &[], outcome, state })
                                }
                                fn trace_pruned(&mut self, _: u32, _: u32, _: &[u64]) -> bool {
                                    self.0.end = Some($crate::generated::OrderedWalk::Missing);
                                    true
                                }
                                fn trace_overflow(&mut self, _: u32, _: u64, _: bool, _: &[u64]) -> bool {
                                    self.0.end = Some($crate::generated::OrderedWalk::Missing);
                                    true
                                }
                                fn trace_build(&mut self, _: u32, _: u32, _: u32, _: u32, _: u64, _: &[u64], _: &$name::State) -> bool {
                                    self.0.malformed()
                                }
                            }
                            if $name::trace::FAMILY {
                                self.end = Some($crate::generated::OrderedWalk::Missing);
                                return 0;
                            }
                            $name::traced_successors(s, &mut Kept(self))
                        }
                    }
                    // a model written before the ordered walk existed has none, and its glob
                    // import below then leaves this stand-in in scope
                    #[allow(dead_code)]
                    fn traced_ordered<S: $crate::generated::MissingOrderedWalk<$name::State>>(s: &$name::State, sink: &mut S) -> u32 {
                        sink.without_walk(s)
                    }
                    let ws_s = s;
                    let mut ws_builds = Builds { visit, end: None };
                    let count = {
                        #[allow(unused_imports)]
                        use $name::*;
                        traced_ordered(ws_s, &mut ws_builds)
                    };
                    ws_builds.end.unwrap_or($crate::generated::OrderedWalk::Walked(count))
                }

                fn traced_successors(s: &Self::St, f: &mut dyn FnMut(u32, &Self::St)) {
                    $name::trace::successors(s, f)
                }

                fn traced_pruned(s: &Self::St, f: &mut dyn FnMut(u32, u32, &[u64])) {
                    $name::trace::pruned(s, f)
                }

                fn decode_pruned_var(s: &Self::St, k: u32, it: &[u64], i: usize) -> $crate::ModelResult<$crate::trace::Val> {
                    $crate::generated::Visitor::decode(|v| $name::trace::pruned_var(s, k, it, i, v))
                }

                fn decode_init_pruned_var(j: usize, i: usize) -> $crate::ModelResult<$crate::trace::Val> {
                    $crate::generated::Visitor::decode(|v| $name::trace::init_pruned_var(j, i, v))
                }

                fn fmt_pruned_var(s: &Self::St, k: u32, it: &[u64], i: usize, out: &mut String) -> $crate::ModelResult<()> {
                    Ok($name::trace::fmt_pruned_var(s, k, it, i, out)?)
                }

                fn fmt_init_pruned_var(j: usize, i: usize, out: &mut String) -> $crate::ModelResult<()> {
                    Ok($name::trace::fmt_init_pruned_var(j, i, out)?)
                }

                fn overflow_action(s: &Self::St, checks: $crate::trace::PrunedChecks) -> Option<$crate::generated::OverflowAction> {
                    let mut first: Option<(u32, $crate::generated::Fault, Option<u64>, $crate::generated::Stage)> = None;
                    // a sequence a pruned successor's capacity cut short leaves the encoding
                    // too where the run checked pruned states, as the search counts it, and
                    // the build Next makes first is the one the search met
                    let cuts = checks == $crate::trace::PrunedChecks::Checked;
                    $name::trace::overflows(s, cuts, |slot, code, site, _| {
                        let fault = $crate::generated::Fault::from_code(code).unwrap_or($crate::generated::Fault::Overflow);
                        // the model's NO_SITE, for a check that names none such as the VIEW's
                        let site = (site != u64::MAX).then_some(site);
                        first.get_or_insert((slot, fault, site, $crate::generated::Stage::of_code(code)));
                    });
                    first.map(|(slot, fault, site, stage)| $crate::generated::OverflowAction::Slot { slot, fault, site, stage })
                }

                fn next_overflow_action(s: &Self::St, checks: $crate::trace::PrunedChecks) -> $crate::generated::NextOverflow {
                    let mut first: Option<(u32, $crate::generated::Fault, Option<u64>)> = None;
                    let cuts = checks == $crate::trace::PrunedChecks::Checked;
                    $name::trace::overflows(s, cuts, |slot, code, site, _| {
                        if $crate::generated::Stage::of_code(code).is_pruning() {
                            return;
                        }
                        let fault = $crate::generated::Fault::from_code(code).unwrap_or($crate::generated::Fault::Overflow);
                        let site = (site != u64::MAX).then_some(site);
                        first.get_or_insert((slot, fault, site));
                    });
                    match first {
                        Some((slot, fault, site)) => $crate::generated::NextOverflow::Action($crate::generated::OverflowAction::Slot {
                            slot,
                            fault,
                            site,
                            stage: $crate::generated::Stage::Next,
                        }),
                        None => $crate::generated::NextOverflow::None,
                    }
                }

                fn decode_overflow_var(s: &Self::St, checks: $crate::trace::PrunedChecks, i: usize) -> $crate::ModelResult<$crate::trace::Val> {
                    let mut first: Option<(u32, u32, Vec<u64>)> = None;
                    let cuts = checks == $crate::trace::PrunedChecks::Checked;
                    $name::trace::overflows(s, cuts, |slot, code, _, it| {
                        first.get_or_insert_with(|| (slot, code, it.to_vec()));
                    });
                    match first {
                        Some((slot, code, it)) if $crate::generated::Stage::of_code(code).is_pruning() => {
                            Self::decode_pruned_var(s, slot, &it, i)
                        }
                        _ => Err($crate::ModelError::msg("no CONSTRAINT or ACTION_CONSTRAINT check stopped a successor Next built from the state")),
                    }
                }

                fn slot_of(fp: u64, cap: u64) -> u64 {
                    $name::slot_of(fp, cap)
                }

                fn live_state(s: &Self::St, init: bool, out: &mut [u64]) -> u32 {
                    $name::live::state(s, init, out)
                }

                fn step_fault(s: &Self::St, t: &Self::St) -> u32 {
                    $name::live::step_fault(s, t)
                }

                fn atom_fault(s: &Self::St, t: &Self::St, k: u32) -> u32 {
                    $name::live::atom_fault(s, t, k)
                }

                fn live_step(s: &Self::St, t: &Self::St, real: bool, out: &mut [u64]) -> u32 {
                    $name::live::step(s, t, real, out)
                }

                fn live_tableau(s: &Self::St, out: &mut [u64]) -> u32 {
                    $name::live::tableau(s, out)
                }

                fn live_init(s: &Self::St, out: &mut [u64]) -> Option<u32> {
                    Some($name::live::init(s, out))
                }
            }
        )*

        /// The generated models compiled in
        pub struct Models;

        impl $crate::generated::Registry for Models {
            const NAMES: &'static [&'static str] = &[$($crate::__model_name!($name $($label)?)),*];

            fn with<F: $crate::generated::WithModel>(name: &str, f: F) -> $crate::ModelResult<F::Out> {
                match name {
                    $($crate::__model_name!($name $($label)?) => Ok(f.run::<$name::Params>()),)*
                    other => {
                        // a registry with no models (`models! {}`) never runs `f`
                        ::core::mem::drop(f);
                        Err($crate::generated::unknown_model(other, Self::NAMES))
                    }
                }
            }
        }
    };
}

/// The name a model `models!` lists answers to: the string it gives after `as`, such as the
/// claim request's model a runner binds to, else the module's identifier
#[doc(hidden)]
#[macro_export]
macro_rules! __model_name {
    ($name:ident) => {
        stringify!($name)
    };
    ($name:ident $label:literal) => {
        $label
    };
}

/// The [`SpecMeta::runtime`] of a model `models!` lists, `[runtime]` or not
#[doc(hidden)]
#[macro_export]
macro_rules! __runtime_meta {
    ($name:ident) => {
        None
    };
    ($name:ident runtime) => {
        Some($crate::rt::RuntimeMeta {
            one_worker: $name::RT_ONE_WORKER,
            prints: $name::RT_PRINTS,
            recovery: {
                #[allow(dead_code)]
                const RT_RECOVERY: Option<(usize, bool, &[u32])> = None;
                {
                    #[allow(unused_imports)]
                    use $name::*;
                    match RT_RECOVERY {
                        Some((seeds, init_reads, through)) => Some($crate::rt::RecoveryEffects { seeds, init_reads, through }),
                        None => None,
                    }
                }
            },
            start: || {
                $name::rt_start();
            },
        })
    };
}

// the repository's own models, which build.rs finds beside this package only in a checkout
#[cfg(any(warpspec_repo_models, all(test, feature = "sweep")))]
models! {
    ewd998_n3 => "../../../model/gen/ewd998_n3.rs",
    ewd998_n4 => "../../../model/gen/ewd998_n4.rs",
    ewd998big_n2 => "../../../model/gen/ewd998big_n2.rs",
    ewd998big_n4 => "../../../model/gen/ewd998big_n4.rs",
    ewd998p5_n4 => "../../../model/gen/ewd998p5_n4.rs",
    lm_c6 => "../../../model/gen/lm_c6.rs",
    lm_c7 => "../../../model/gen/lm_c7.rs",
    lm_c8 => "../../../model/gen/lm_c8.rs",
    lm_c9 => "../../../model/gen/lm_c9.rs",
    lm_c10 => "../../../model/gen/lm_c10.rs",
    lm_n4c3 => "../../../model/gen/lm_n4c3.rs",
    lm_n4c4 => "../../../model/gen/lm_n4c4.rs",
    lm_n4c5 => "../../../model/gen/lm_n4c5.rs",
    pc_r2 => "../../../model/gen/pc_r2.rs",
    pc_r3 => "../../../model/gen/pc_r3.rs",
    kvs_small => "../../../model/gen/kvs_small.rs",
    kvs_medium => "../../../model/gen/kvs_medium.rs",
    kvs_large => "../../../model/gen/kvs_large.rs",
    voting => "../../../model/gen/voting.rs",
    german_data => "../../../model/gen/german_data.rs",
    german_control => "../../../model/gen/german_control.rs",
    german_cmp => "../../../model/gen/german_cmp.rs",
    kvs_medium_nosym => "../../../model/gen/kvs_medium_nosym.rs",
    pc_a4 => "../../../model/gen/pc_a4.rs",
    trace_diehard => "../../../model/gen/trace_diehard.rs",
    trace_mcdieharder => "../../../model/gen/trace_mcdieharder.rs",
    trace_missionaries => "../../../model/gen/trace_missionaries.rs",
    trace_hanoi => "../../../model/gen/trace_hanoi.rs",
    trace_deadlock => "../../../model/gen/trace_deadlock.rs",
    trace_rich => "../../../model/gen/trace_rich.rs",
    trace_values => "../../../model/gen/trace_values.rs",
    trace_wideseq => "../../../model/gen/trace_wideseq.rs",
    trace_twoinv => "../../../model/gen/trace_twoinv.rs",
    continue_all => "../../../model/gen/continue_all.rs",
    trace_overflow => "../../../model/gen/trace_overflow.rs",
    trace_familycut => "../../../model/gen/trace_familycut.rs",
    trace_deadinv => "../../../model/gen/trace_deadinv.rs",
    trace_widedead => "../../../model/gen/trace_widedead.rs",
    trace_initinv => "../../../model/gen/trace_initinv.rs",
    trace_widenext => "../../../model/gen/trace_widenext.rs",
    trace_samelevel => "../../../model/gen/trace_samelevel.rs",
    trace_invdepths => "../../../model/gen/trace_invdepths.rs",
    view_init_error => "../../../model/gen/view_init_error.rs",
    view_init_inv => "../../../model/gen/view_init_inv.rs",
    live_stayslow => "../../../model/gen/live_stayslow.rs",
    live_weak => "../../../model/gen/live_weak.rs",
    live_strong => "../../../model/gen/live_strong.rs",
    live_idle => "../../../model/gen/live_idle.rs",
    live_unfair => "../../../model/gen/live_unfair.rs",
    live_eachdone => "../../../model/gen/live_eachdone.rs",
    live_loop => "../../../model/gen/live_loop.rs",
    live_anglestutter => "../../../model/gen/live_anglestutter.rs",
    live_square_order => "../../../model/gen/live_square_order.rs",
    live_source_atom => "../../../model/gen/live_source_atom.rs",
    live_counter => "../../../model/gen/live_counter.rs",
    live_counter_action => "../../../model/gen/live_counter_action.rs",
    live_counter_init => "../../../model/gen/live_counter_init.rs",
    live_term => "../../../model/gen/live_term.rs",
    live_review_enabled => "../../../model/gen/live_review_enabled.rs",
    live_review_mixed => "../../../model/gen/live_review_mixed.rs",
    live_strong_only => "../../../model/gen/live_strong_only.rs",
    live_action_order => "../../../model/gen/live_action_order.rs",
    live_pure_order => "../../../model/gen/live_pure_order.rs",
    live_init_order => "../../../model/gen/live_init_order.rs",
    live_init_replay => "../../../model/gen/live_init_replay.rs",
    live_init_prune_div => "../../../model/gen/live_init_prune_div.rs",
    live_safety_order => "../../../model/gen/live_safety_order.rs",
    live_safety_order_dead => "../../../model/gen/live_safety_order_dead.rs",
    live_fair_walk => "../../../model/gen/live_fair_walk.rs",
    live_ewd998_atd => "../../../model/gen/live_ewd998_atd.rs",
    live_aba_asyn_byz => "../../../model/gen/live_aba_asyn_byz.rs",
    trace_pruned => "../../../model/gen/trace_pruned.rs",
    trace_pruned_init => "../../../model/gen/trace_pruned_init.rs",
    pruned_seq_prop => "../../../model/gen/pruned_seq_prop.rs",
    init_prop_error => "../../../model/gen/init_prop_error.rs",
    init_prop_error_pruned => "../../../model/gen/init_prop_error_pruned.rs",
    seq_cap_enabled => "../../../model/gen/seq_cap_enabled.rs",
    pruned_seq_guard_fold => "../../../model/gen/pruned_seq_guard_fold.rs",
    pruned_seq_guard_fork => "../../../model/gen/pruned_seq_guard_fork.rs",
    pruned_seq_guard_elem => "../../../model/gen/pruned_seq_guard_elem.rs",
    spill_all_pruned => "../../../model/gen/spill_all_pruned.rs",
    spill_full_pruned => "../../../model/gen/spill_full_pruned.rs",
    pruned_unshown => "../../../model/gen/pruned_unshown.rs",
    pruned_kept_trace => "../../../model/gen/pruned_kept_trace.rs",
    trace_constraint_fault => "../../../model/gen/trace_constraint_fault.rs",
    sym_sparse => "../../../model/gen/sym_sparse.rs",
    sym_wide_seq => "../../../model/gen/sym_wide_seq.rs",
    sym_wide_split => "../../../model/gen/sym_wide_split.rs",
}

// a build outside the repository without the sweep feature has no models of its own
#[cfg(all(not(feature = "sweep"), not(warpspec_repo_models)))]
models! {}

// with the sweep feature the runner binary lists its models instead (src/main.rs)

#[derive(clap::Args, Clone)]
pub struct GenArgs {
    /// Generated model name (model/gen/<name>.rs)
    #[arg(long, required_unless_present_any = ["lib", "installed"], conflicts_with_all = ["lib", "installed"])]
    pub model: Option<String>,
    /// A model library to load instead (`model_abi`): a shared library exporting
    /// `warpspec_model_vtable`, which runs on the CPU only
    #[arg(long, value_name = "PATH", conflicts_with = "installed")]
    pub lib: Option<std::path::PathBuf>,
    /// Run the model the embedding process installed through `model_abi::install` before
    /// calling [`crate::main_from`], such as one a JIT compiled in that process
    #[arg(long, hide = true)]
    pub installed: bool,
    /// Ablation: emit code inlined at every action (`successors_inline`), not the mask loop
    #[arg(long)]
    pub inline: bool,
    /// Run the safety search only, leaving the model's liveness, action and initial-state
    /// PROPERTIES unchecked
    #[arg(long)]
    pub skip_liveness: bool,
    /// How the liveness pass searches the state graph for a fair cycle
    #[arg(long, value_enum, default_value_t)]
    pub liveness_engine: crate::fair::LiveEngine,
    #[command(flatten)]
    pub live_caps: crate::fair::LiveCaps,
    /// Report no deadlock, whatever the cfg's CHECK_DEADLOCK says
    #[arg(long)]
    pub no_deadlock: bool,
    /// Key the visited set on 128-bit fingerprints: the 64-bit fingerprint beside a second,
    /// independent hash, so two states whose 64-bit fingerprints collide stay apart. The CPU
    /// searches only, with the Tarjan liveness pass, and without the compact set (--compact)
    #[arg(long)]
    pub fp128: bool,
    #[command(flatten)]
    pub trace: TraceArgs,
}

/// Where a run's model comes from
#[derive(Clone, Copy)]
pub enum Source<'a> {
    /// A generated model compiled into this runner, by name
    Compiled(&'a str),
    /// A model library loaded through the model ABI
    Library(&'a std::path::Path),
    /// A model the embedding process installed through the model ABI
    Installed,
}

impl GenArgs {
    pub fn source(&self) -> Source<'_> {
        match (&self.model, &self.lib) {
            (_, Some(lib)) => Source::Library(lib),
            (Some(m), None) => Source::Compiled(m),
            (None, None) if self.installed => Source::Installed,
            (None, None) => unreachable!("clap requires --model, --lib or --installed"),
        }
    }

    /// Whether the run reports a state with no successor as a deadlock
    pub fn deadlock<P: Spec>(&self) -> bool {
        P::meta().check_deadlock && !self.no_deadlock
    }
}

/// A driver's result, which a run whose arena left an operation unanswered gives up
pub trait Answer {
    /// The result of a run that met an operation its arena could neither answer nor raise
    /// as TLC's error, `why`
    fn unanswered(self, why: ArenaUnanswered) -> Self;
}

impl<T> Answer for Result<T> {
    fn unanswered(self, why: ArenaUnanswered) -> Self {
        // whatever the run found came after an operation whose failure the compiled code
        // raised as an error TLC may not raise, so none of it is TLC's answer
        match why {
            ArenaUnanswered::Unsettled(why) => Err(Report::new(crate::HostStop::unsettled(format!(
                "the compiled model cannot settle TLC's answer: {why}"
            )))),
            ArenaUnanswered::Internal(why) => Err(eyre!(
                "the compiled model hit an invalid arena handle: {why}"
            )),
        }
    }
}

/// `f`, given up once it ends if the model's arena left an operation unanswered
/// ([`InternHooks::unanswered`])
pub(crate) struct Settled<F>(pub(crate) F);

impl<F: WithModel<Out: Answer>> WithModel for Settled<F> {
    type Out = F::Out;

    fn run<P: Spec>(self) -> F::Out {
        let out = self.0.run::<P>();
        match P::meta().intern.and_then(|intern| (intern.unanswered)()) {
            Some(why) => out.unanswered(why),
            None => out,
        }
    }
}

/// Runs `f` with the model `args` names, installing the model library first when it names
/// one (`model_abi`)
pub fn with_spec<M: Registry, F: WithModel<Out: Answer>>(args: &GenArgs, f: F) -> Result<F::Out> {
    load_library(args)?;
    with_installed::<M, F>(args, f)
}

/// Installs the model library `args` names, when it names one
fn load_library(args: &GenArgs) -> Result<()> {
    match args.source() {
        #[cfg(feature = "dynamic")]
        Source::Library(path) => crate::model_abi::load(path),
        #[cfg(not(feature = "dynamic"))]
        Source::Library(lib) => bail!("this runner was built without the dynamic feature, so it cannot load the model library {}", lib.display()),
        #[cfg(feature = "dynamic")]
        Source::Installed => Ok(()),
        #[cfg(not(feature = "dynamic"))]
        Source::Installed => bail!("this runner was built without the dynamic feature, so no model can be installed in it"),
        Source::Compiled(_) => Ok(()),
    }
}

/// Runs `f` with the model `args` names on 64-bit fingerprints only, without compiling `f` for
/// [`Wide`] (used by drivers like simulation and trace conformance that refuse `--fp128`)
pub fn with_spec_64<M: Registry, F: WithModel<Out: Answer>>(args: &GenArgs, f: F) -> Result<F::Out> {
    if args.fp128 {
        return Err(fp128_refused("this command"));
    }
    with_plain_spec::<M, F>(args, f)
}

/// Runs `f` with the model `args` names as the model itself, whatever `--fp128` says, for a
/// driver that keeps its keys at either width
pub(crate) fn with_plain_spec<M: Registry, F: WithModel<Out: Answer>>(args: &GenArgs, f: F) -> Result<F::Out> {
    load_library(args)?;
    with_plain_installed::<M, F>(args, f)
}

/// [`with_plain_spec`] for a model library already installed
pub(crate) fn with_plain_installed<M: Registry, F: WithModel<Out: Answer>>(args: &GenArgs, f: F) -> Result<F::Out> {
    let f = Settled(f);
    match args.source() {
        Source::Compiled(m) => M::with(m, f),
        #[cfg(feature = "dynamic")]
        Source::Library(_) | Source::Installed => Ok(crate::model_abi::with_dynamic!(P, f.run::<P>())),
        #[cfg(not(feature = "dynamic"))]
        Source::Library(_) | Source::Installed => bail!("this runner was built without the dynamic feature, so it runs no model library"),
    }
}

/// `f` run with the model keyed on 128-bit fingerprints ([`Wide`])
struct Widened<F>(F);

impl<F: WithModel> WithModel for Widened<F> {
    type Out = F::Out;

    fn run<P: Spec>(self) -> F::Out {
        self.0.run::<Wide<P>>()
    }
}

/// Runs `f` with the model `args` names: one `M` compiles in, or the installed model library
/// at its width, keyed on 128-bit fingerprints under `--fp128`
pub(crate) fn with_installed<M: Registry, F: WithModel<Out: Answer>>(args: &GenArgs, f: F) -> Result<F::Out> {
    if !args.fp128 {
        return with_plain_installed::<M, F>(args, f);
    }
    let f = Settled(f);
    match args.source() {
        Source::Compiled(m) => M::with(m, Widened(f)),
        #[cfg(feature = "dynamic")]
        Source::Library(_) | Source::Installed => crate::model_abi::with_wide_dynamic!(P, f.run::<Wide<P>>()),
        #[cfg(not(feature = "dynamic"))]
        Source::Library(_) | Source::Installed => bail!("this runner was built without the dynamic feature, so it runs no model library"),
    }
}

/// Optional custom slot-hash callback for [`FpTable`]; `None` uses the standard shift-multiply
/// hash `((fp >> 32) * cap) >> 32`
pub(crate) type SlotHash = Option<fn(u64, u64) -> u64>;

/// The [`SlotHash`] for `P`
#[inline(always)]
pub(crate) fn slot_hash<P: Spec>() -> SlotHash {
    (!P::STANDARD_SLOT_HASH).then_some(P::slot_of)
}

/// Fingerprint keys in slots, each found by probing from the slot its low word gives: the CPU
/// twin of the kernel's set, with one 64-bit word a slot for the 64-bit fingerprint and two
/// (`lo`, `hi`) for a 128-bit one
///
/// A 128-bit insert claims a slot by a compare-and-swap of its `lo` word from 0, then publishes
/// `hi`. Neither word of a key is ever 0, so a claimed slot whose `hi` still reads 0 is one
/// another insert is about to publish: an insert that meets its own `lo` there waits for `hi`,
/// and only then knows whether the slot holds its key or one that shares its `lo`, past which it
/// probes on. Every insert of one key walks the same slots in the same order, so one claims a
/// slot for it and the others find it there. Reads with no insert running beside them see every
/// key whole
pub(crate) struct FpTable<K: FpKey> {
    words: Box<[AtomicU64]>,
    slot_hash: SlotHash,
    _key: std::marker::PhantomData<K>,
}

/// `n` zeroed entries of `words` atomic words, `what` naming them in the error the system's
/// refusal gives, since the in-process runner cannot report an allocation that aborts
pub(crate) fn zeroed_atomics(n: u64, words: u64, what: &str) -> Result<Box<[AtomicU64]>> {
    // a zeroed allocation leaves untouched pages unmapped, so a generous table costs what it holds
    let zeros = crate::fair::zeroed::<u64>(n, words, what)?.into_boxed_slice();
    // SAFETY: AtomicU64 has the size and alignment of u64, and the box owns the slice
    Ok(unsafe { Box::from_raw(Box::into_raw(zeros) as *mut [AtomicU64]) })
}

/// What [`FpTable::insert`] did with a key
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Inserted {
    /// The table held it already, in this slot
    Present(usize),
    /// It went into this slot
    Added(usize),
    /// Every slot holds another key
    Full,
}

impl<K: FpKey> FpTable<K> {
    pub(crate) fn new(cap: u64, slot_hash: SlotHash) -> Result<Self> {
        const { assert!(K::WORDS == 1 || K::WORDS == 2, "a slot holds a key of one or two words") };
        Ok(Self {
            words: zeroed_atomics(cap, K::WORDS as u64, "the fingerprint table")?,
            slot_hash,
            _key: std::marker::PhantomData,
        })
    }

    #[inline(always)]
    pub(crate) fn slot_hash(&self) -> SlotHash {
        self.slot_hash
    }

    #[inline(always)]
    fn slot_of(&self, fp: u64, cap: u64) -> u64 {
        match self.slot_hash {
            None => ((fp >> 32) * cap) >> 32,
            Some(f) => f(fp, cap),
        }
    }

    /// Bytes one slot takes
    pub(crate) const SLOT_BYTES: u64 = 8 * K::WORDS as u64;

    /// Slots it has
    #[inline(always)]
    pub(crate) fn cap(&self) -> u64 {
        (self.words.len() / K::WORDS) as u64
    }

    /// The key in slot `i`, None for an empty one; no insert may run concurrently
    #[inline(always)]
    pub(crate) fn key_at(&self, i: usize) -> Option<K> {
        let at = i * K::WORDS;
        let mut w = [0u64; 2];
        for (k, x) in w[..K::WORDS].iter_mut().enumerate() {
            *x = self.words[at + k].load(Ordering::Relaxed);
        }
        (w[0] != 0).then(|| K::get(&w))
    }

    /// Empties slot `i`; no insert may run concurrently on that slot
    pub(crate) fn clear(&self, i: usize) {
        for w in &self.words[i * K::WORDS..(i + 1) * K::WORDS] {
            w.store(0, Ordering::Relaxed);
        }
    }

    /// Puts `fp` in the table, unless it is there
    #[inline(always)]
    pub(crate) fn insert(&self, fp: K) -> Inserted {
        let words = &self.words;
        let cap = self.cap();
        let lo = fp.lo();
        let mut i = self.slot_of(lo, cap);
        for _ in 0..cap {
            let at = i as usize * K::WORDS;
            let slot = &words[at];
            let mut cur = slot.load(Ordering::Relaxed);
            if cur == 0 {
                match slot.compare_exchange(0, lo, Ordering::Relaxed, Ordering::Relaxed) {
                    Ok(_) => {
                        Self::publish(words, at, fp);
                        return Inserted::Added(i as usize);
                    }
                    Err(actual) => cur = actual,
                }
            }
            if cur == lo && Self::rest_is(words, at, fp) {
                return Inserted::Present(i as usize);
            }

            i += 1;
            if i == cap {
                i = 0;
            }
        }

        Inserted::Full
    }

    /// Writes the words of `fp` past its `lo` into the slot at word `at`, whose `lo` this
    /// insert has just claimed
    #[inline(always)]
    fn publish(words: &[AtomicU64], at: usize, fp: K) {
        if K::WORDS > 1 {
            let mut w = [0u64; 2];
            fp.put(&mut w);
            words[at + 1].store(w[1], Ordering::Release);
        }
    }

    /// Whether the slot at word `at`, whose `lo` is `fp`'s, holds `fp`, waiting for an insert
    /// that claimed it to publish the rest of its key
    #[inline(always)]
    fn rest_is(words: &[AtomicU64], at: usize, fp: K) -> bool {
        if K::WORDS == 1 {
            return true;
        }
        let mut w = [0u64; 2];
        fp.put(&mut w);
        let mut spins = 0u32;
        loop {
            match words[at + 1].load(Ordering::Acquire) {
                // claimed, not yet published: the insert that claimed it stores hi next
                0 => {
                    #[cfg(test)]
                    tests::resume_publisher(words, at);
                    spins += 1;
                    if spins < 64 {
                        std::hint::spin_loop();
                    } else {
                        std::thread::yield_now();
                    }
                }
                hi => return hi == w[1],
            }
        }
    }

    /// The word a probe for `fp` starts at
    #[inline(always)]
    pub(crate) fn first_word(&self, fp: K) -> Option<&AtomicU64> {
        self.words.get(self.slot_of(fp.lo(), self.cap()) as usize * K::WORDS)
    }

    /// The slot that holds `fp`; no insert may run concurrently
    #[inline(always)]
    pub(crate) fn find_slot(&self, fp: K) -> Option<usize> {
        let words = &self.words;
        let cap = self.cap();
        let lo = fp.lo();
        let mut i = self.slot_of(lo, cap);
        for _ in 0..cap {
            let at = i as usize * K::WORDS;
            match words[at].load(Ordering::Relaxed) {
                0 => return None,
                cur if cur == lo && Self::rest_is(words, at, fp) => return Some(i as usize),
                _ => {}
            }
            i += 1;
            if i == cap {
                i = 0;
            }
        }
        None
    }
}

/// The compact visited set (store/src/cset.rs) in host memory
pub(crate) struct CSet {
    pub(crate) g: cset::Geo,
    pub(crate) w: Box<[AtomicU64]>,
}

// the drivers call these once a state from a runner, another crate, so they carry #[inline]
impl CSet {
    pub(crate) fn from_buckets(count: crate::BucketCount) -> Result<Self> {
        let nb = count.get();
        let w = zeroed_atomics(nb, cset::WORDS as u64, "the --compact set")?;
        Ok(Self { g: cset::Geo::new(nb), w })
    }

    #[inline]
    pub(crate) fn word(&self, j: u64, k: usize) -> &AtomicU64 {
        &self.w[j as usize * cset::WORDS + k]
    }

    /// Whether the set holds `fp`; no insert may run concurrently
    #[inline]
    pub(crate) fn has(&self, fp: u64) -> bool {
        self.g.has(|j| std::array::from_fn(|k| self.word(j, k).load(Ordering::Relaxed)), fp)
    }

    /// Adds `fp`, absent and distinct from every concurrent insert; false when full
    #[inline]
    pub(crate) fn add(&self, fp: u64) -> bool {
        self.g.add(
            |j| cset::count(self.word(j, 7).load(Ordering::Relaxed)),
            |j| {
                let a = self.word(j, 7);
                let mut cur = a.load(Ordering::Relaxed);
                loop {
                    let n = cset::count(cur);
                    if n >= self.g.per {
                        return None;
                    }

                    match a.compare_exchange_weak(cur, cur + (1 << cset::COUNT_SHIFT), Ordering::Relaxed, Ordering::Relaxed) {
                        Ok(_) => return Some(n),
                        Err(seen) => cur = seen,
                    }
                }
            },
            |j, k, bits| {
                self.word(j, k).fetch_or(bits, Ordering::Relaxed);
            },
            fp,
        )
    }
}

/// The process's peak resident memory in bytes, from /proc/self/status
pub(crate) fn peak_rss() -> Option<u64> {
    let s = std::fs::read_to_string("/proc/self/status").ok()?;
    let line = s.lines().find(|l| l.starts_with("VmHWM:"))?;
    Some(line.split_whitespace().nth(1)?.parse::<u64>().ok()? * 1024)
}

pub(crate) fn summary<P: Spec>(mode: &str, t: &Totals, secs: f64, extra: Value) -> Value {
    warpspec_abi::wire::RunnerTotals {
        init: t.init, init_generated: P::meta().init_generated, distinct: t.distinct,
        generated_all: t.gen_all, generated_in_model: Some(t.gen_in), depth: t.depth,
        widest_level: Some(t.widest), seconds: secs, queue: None, dfid: None,
        distinct_per_s: Some(t.distinct as f64 / secs.max(1e-9)), generated_per_s: Some(t.gen_all as f64 / secs.max(1e-9)),
    }.record(P::meta().name, mode, P::W * 8, extra)
}

/// A breadth-first stop's summary when warpspec cannot give TLC's totals at it, with why
pub fn unknown_totals(why: &str) -> Value {
    serde_json::json!({ "stopped_bfs_unknown": why })
}

/// Depth-first iterative deepening over behaviors of at most `max_depth` states, TLC's
/// `-dfid` (`dfid.rs`): safety only, on one thread, as TLC runs it
pub struct CpuDfid<'a> {
    pub args: &'a GenArgs,
    pub max_depth: u32,
}

impl WithModel for CpuDfid<'_> {
    type Out = Result<Value>;

    fn run<P: Spec>(self) -> Result<Value> {
        let Self { args, max_depth } = self;
        if !args.skip_liveness && P::meta().live.on {
            return Err(Report::new(crate::HostStop::need_skip_liveness(
                "--dfid checks invariants, []P properties and deadlock only; the model has other PROPERTIES, so pass --skip-liveness",
            )));
        }
        // TLC's depth-first workers take successors in a random order, and under a VIEW the order
        // picks which state stands for each view, so its counts and verdict follow no fixed order;
        // the search also never stops at `INIT_ERROR`
        if P::meta().view {
            return Err(crate::HostStop::unsupported("--dfid under the cfg's VIEW is not supported: which state stands for each view depends on the depth-first order, which TLC randomizes").into());
        }
        if writes_registers::<P>() {
            return Err(crate::HostStop::unsupported(format!("{WRITES_REGISTERS}, which --dfid checks once a state's successors are all found; run without --dfid")).into());
        }
        rt_begin::<P>(1, InitEffects::InitFirst)?;

        crate::dfid::run::<P>(args.inline, max_depth, !args.trace.no_trace, args.deadlock::<P>())
    }
}

/// Walks random behaviors of one model, `crate::simulate::run`
pub struct Simulate<'a> {
    pub args: &'a GenArgs,
    pub threads: usize,
    pub sim: &'a crate::simulate::SimArgs,
}

impl WithModel for Simulate<'_> {
    type Out = Result<Value>;

    fn run<P: Spec>(self) -> Result<Value> {
        // the generated Init keeps one state per view, so a walk could not start from the others
        if P::meta().view {
            return Err(crate::HostStop::unsupported("--simulate under the cfg's VIEW is not supported: the model's initial states are deduplicated by view, so a walk could not start from every one").into());
        }

        // TLC's simulator does Init's own effects before it checks a state, and the
        // CONSTRAINT's on each initial state once that state's invariants hold
        let threads = rt_begin::<P>(self.threads, InitEffects::InitFirst)?;
        crate::simulate::run::<P>(self.args, threads, self.sim)
    }
}

pub(crate) fn claim_refusal(
    why: impl Into<String>,
    progress: warpspec_abi::wire::claim::Progress,
) -> warpspec_abi::wire::claim::SearchExit {
    use warpspec_abi::wire::claim::{EngineStop, SearchExit, Stop};
    SearchExit::Stopped(EngineStop {
        reason: Stop::Refusal {
            reason: why.into().try_into().expect("nonempty refusal"),
        },
        progress,
    })
}

pub(crate) fn claim_unsettled(
    why: impl Into<String>,
    progress: warpspec_abi::wire::claim::Progress,
) -> warpspec_abi::wire::claim::SearchExit {
    use warpspec_abi::wire::claim::{EngineStop, SearchExit, Stop};
    SearchExit::Stopped(EngineStop {
        reason: Stop::Unsettled {
            reason: why.into().try_into().expect("nonempty unsettled reason"),
        },
        progress,
    })
}

pub(crate) fn claim_internal(
    why: impl Into<String>,
    progress: warpspec_abi::wire::claim::Progress,
) -> warpspec_abi::wire::claim::SearchExit {
    use warpspec_abi::wire::claim::{EngineStop, SearchExit, Stop};
    SearchExit::Stopped(EngineStop {
        reason: Stop::Internal {
            message: why.into().try_into().expect("nonempty internal message"),
        },
        progress,
    })
}

/// Original generated search, without the standalone driver's diagnostic passes
pub struct ClaimSearch<'a> {
    /// The installed model the search runs, by name: the request's own model for a runner
    /// built for one run, or the label a cached runner's one model carries
    /// ([`crate::EXIT_MODEL_ENV`]); the claim still answers the request
    pub model: &'a str,
    /// The model and search to run
    pub request: &'a warpspec_abi::wire::claim::Request,
    /// Limits and key representation for this run
    pub storage: &'a crate::Storage,
}
impl WithModel for ClaimSearch<'_> {
    type Out = Result<crate::HostExit>;

    fn run<P: Spec>(self) -> Self::Out {
        use crate::search::{Discoveries, RouteRefusal};
        use crate::{HostExit, Registers, SeenStates};
        use warpspec_abi::wire::claim::{EngineStop, ExitClaim, Progress, SearchExit, Stop};
        let request = self.request;
        let meta = P::meta();
        if request.words.get() != P::words() as u64 || self.model != meta.name {
            bail!("request does not identify the installed model");
        }
        let mut seen = Discoveries::<P>::new(self.storage)?;
        let outcome = match RouteRefusal::of::<P>() {
            Some(RouteRefusal(why)) => claim_refusal(why, Progress::BeforeInit),
            None => crate::search::run::<P>(&mut seen, request, self.storage)?,
        };
        // any non-unsettled, non-internal outcome reached after a declined value-core operation
        // or invalid handle cannot prove TLC's verdict, counts, or fault; replace it before
        // admitting the claim
        let outcome = match outcome {
            SearchExit::Stopped(EngineStop {
                reason: Stop::Unsettled { .. } | Stop::Internal { .. },
                ..
            }) => outcome,
            other => match meta.intern.and_then(|h| (h.unanswered)()) {
                Some(why) => why.into_stop(Progress::Unavailable),
                None => other,
            },
        };
        let mut claim = ExitClaim::new(request.clone(), outcome)?;
        if let Some(dispatch) = seen.dispatch {
            claim = claim.with_dispatch(dispatch);
        }
        if let SearchExit::Stopped(stop) = claim.outcome() {
            let arena = match stop.reason {
                Stop::Fork { .. } => meta.intern.map(|h| (h.export)()),
                _ => None,
            };
            return Ok(HostExit::admit(claim, Registers::Unavailable {}, SeenStates::Unavailable {})?
                .with_state(arena, None));
        }
        // the search records the index it ended with wherever it opened a checkpoint
        let checkpoint = seen.checkpoint.as_ref().zip(seen.index).map(|(ck, index)| ck.summary(index));
        if matches!(claim.outcome(), SearchExit::Bfs(warpspec_abi::wire::claim::BfsExit::Paused(_))) {
            return Ok(HostExit::admit(claim, Registers::Unavailable {}, SeenStates::Unavailable {})?
                .with_state(None, checkpoint));
        }
        let registers = if meta.runtime.is_some() {
            Registers::Recorded {
                entries: crate::rt::snapshot().into_iter().collect(),
            }
        } else {
            Registers::Unchanged {}
        };
        let index = seen.index;
        let liveness = seen.liveness.take();
        let states = if matches!(claim.outcome(), SearchExit::Simulate(_)) {
            SeenStates::NotTracked {}
        } else if request.seen_states {
            SeenStates::Recorded { states: seen.into_words()? }
        } else {
            SeenStates::Verify {}
        };
        let arena = meta.intern.map(|h| (h.export)());
        Ok(HostExit::admit(claim, registers, states)?
            .with_state(arena, checkpoint)
            .with_index(index)
            .with_liveness(liveness))
    }
}


#[cfg(test)]
mod tests {
    use super::*;
    use crate::bfs::test_support::{args, breadth_first};

    #[test]
    fn arena_unanswered_classifies_invalid_handle_as_internal_fault() {
        use warpspec_abi::wire::claim::{EngineStop, Progress, SearchExit, Stop};
        use warpspec_intern::{Handle, ResourceStop, Unanswered};

        let invalid = Unanswered::InvalidHandle(Handle::FAILED);
        let mapped_invalid = ArenaUnanswered::from_intern(&invalid);
        assert!(matches!(mapped_invalid, ArenaUnanswered::Internal(_)));
        assert!(matches!(
            mapped_invalid.into_stop(Progress::Unavailable),
            SearchExit::Stopped(EngineStop { reason: Stop::Internal { .. }, .. })
        ));

        let stopped = Unanswered::Stopped(ResourceStop::Capacity { table: "value" });
        let mapped_stopped = ArenaUnanswered::from_intern(&stopped);
        assert!(matches!(mapped_stopped, ArenaUnanswered::Unsettled(_)));
        assert!(matches!(
            mapped_stopped.into_stop(Progress::BeforeInit),
            SearchExit::Stopped(EngineStop { reason: Stop::Unsettled { .. }, .. })
        ));
    }

    #[test]
    fn decoder_failure_takes_precedence_over_visitor_output() {
        let _runtime = crate::rt::test_support::runtime_alone();
        use warpspec_trace::layout::DecodeError;

        let result = Visitor::decode(|visitor| {
            visitor.0.int(7);
            Err(DecodeError::InvalidHandle(u32::MAX))
        });
        assert_eq!(result.unwrap_err().downcast_ref::<DecodeError>(), Some(&DecodeError::InvalidHandle(u32::MAX)));
        assert_eq!(Visitor::decode(|visitor| visitor.0.int(7)).unwrap(), trace::Val::Int(7));
    }

    // the registry a build with no models of its own lists, as the packaged crate's default
    // build does, under the release build's `-D warnings`, beside a caller's own `drop`
    mod empty_registry {
        #![deny(warnings)]
        pub fn drop(_: ()) {}
        crate::models! {}
    }

    #[test]
    fn a_completed_recount_has_no_competing_property_failure() {
        let _runtime = crate::rt::test_support::runtime_alone();
        use warpspec_abi::wire::{Property, PropertyStatus};
        assert!(!PropertyStatus::placed_failure(&PropertyStatus::Ok.record()));
        let failure = PropertyStatus::PropertyViolated { kind: Property::Action, property: "Step".into() };
        assert!(PropertyStatus::placed_failure(&failure.record()));
    }

    #[test]
    fn an_empty_registry_names_no_model_and_refuses_every_name() {
        let _runtime = crate::rt::test_support::runtime_alone();
        struct Never;
        impl WithModel for Never {
            type Out = ();
            fn run<P: Spec>(self) {
                unreachable!("an empty registry runs no model")
            }
        }
        empty_registry::drop(());
        assert!(<empty_registry::Models as Registry>::NAMES.is_empty());
        let e = <empty_registry::Models as Registry>::with("ewd998_n3", Never).unwrap_err();
        assert_eq!(e.to_string(), "unknown generated model ewd998_n3; have ");
    }

    #[test]
    fn enabled_over_a_cut_short_append_stops_the_run() {
        let _runtime = crate::rt::test_support::runtime_alone();
        // TLC finds Inv violated in the initial state, where ENABLED tests Len(Append(s, 1))
        // of a sequence at its cap; the checker cannot hold that value, so it stops rather
        // than evaluate ENABLED on the cut-short one and pass
        let e = breadth_first(&args("seq_cap_enabled"), 1).run::<seq_cap_enabled::Params>().unwrap_err();
        assert_eq!(
            e.to_string(),
            "checker error: encoding overflow in invariant Inv"
        );
    }

    #[test]
    fn a_lookup_probes_past_collisions_and_stops_at_empty_or_cap() {
        let _runtime = crate::rt::test_support::runtime_alone();
        type M = Collide<false>;
        let table = FpTable::new(4, slot_hash::<M>()).unwrap();
        let fps = [10u64, 20, 30, 40];
        for &fp in &fps[..3] {
            assert!(matches!(table.insert(fp), Inserted::Added(_)));
            assert!(table.find_slot(fp).is_some());
        }
        assert_eq!(table.find_slot(fps[3]), None);
        assert!(matches!(table.insert(fps[3]), Inserted::Added(_)));
        for &fp in &fps {
            assert!(table.find_slot(fp).is_some());
        }
        // table is completely full: absent key must still terminate and return false
        assert_eq!(table.find_slot(99), None);
        assert_eq!(table.insert(99), Inserted::Full);
    }

    /// Levels below the root of [`Collide`]'s binary tree
    const TREE_LEVELS: u64 = 6;

    /// A binary tree of states `[a, b]`, `b` one of the `2^a` nodes of level `a`, each with
    /// children `[a + 1, 2b]` and `[a + 1, 2b + 1]` down to level [`TREE_LEVELS`], whose 64-bit
    /// fingerprint drops `b`'s lowest bit, so each pair of siblings collides, while
    /// `fingerprint_hi` hashes the whole state. When `INV`, the invariant fails on the last
    /// node of the deepest level, which only the odd children lead to
    struct Collide<const INV: bool>;

    impl<const INV: bool> Spec for Collide<INV> {
        const W: usize = 2;
        type St = [u64; 2];
        type Fp = u64;

        fn meta() -> &'static SpecMeta {
            static META: SpecMeta = SpecMeta {
                name: "collide_mock",
                code: ModelCode::Generated(b"collide_mock"),
                check_deadlock: false,
                symmetry: false,
                init_generated: 1,
                init_error: None,
                view: false,
                invariant_names: &["Inv"],
                inv_one_code: true,
                var_names: &["a", "b"],
                slot_names: &["Step", "Step"],
                tlc_action_ids: &[0, 0],
                init_pruned: &[],
                init_replay: InitReplay::Indexed(&[]),
                pruned_checks: false,
                dense_key_bits: 0,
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
            static INIT: [[u64; 2]; 1] = [[0, 0]];
            &INIT
        }

        fn load(w: &[u64]) -> Self::St {
            [w[0], w[1]]
        }

        fn successors<K: GenSink<Self::St>>(s: &Self::St, _: bool, sink: &mut K) -> u32 {
            if s[0] == TREE_LEVELS {
                return 0;
            }
            for t in [[s[0] + 1, 2 * s[1]], [s[0] + 1, 2 * s[1] + 1]] {
                sink.generated();
                sink.emit(&t);
            }
            2
        }

        fn invariants_hold(s: &Self::St) -> u32 {
            u32::from(INV && *s == [TREE_LEVELS, (1 << TREE_LEVELS) - 1])
        }

        fn fingerprint(s: &Self::St) -> u64 {
            ((s[0] + 1) << 40) | ((s[1] >> 1) + 1)
        }

        fn fingerprint_hi(s: &Self::St) -> u64 {
            (((s[0] + 1) << 40) | (s[1] + 1)).rotate_left(17)
        }

        fn fp(s: &Self::St) -> u64 {
            Self::fingerprint(s)
        }

        fn narrow<V: Narrow<Self>>(v: V) -> Option<V::Out> {
            Some(v.run())
        }

        fn slot_of(fp: u64, cap: u64) -> u64 {
            fp.wrapping_mul(0x9e37_79b9_7f4a_7c15) % cap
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

        fn decode_var(s: &Self::St, i: usize) -> Result<crate::trace::Val> {
            Ok(crate::trace::Val::Int(s[i] as i64))
        }

        fn fmt_var(s: &Self::St, i: usize, out: &mut String) -> Result<()> {
            out.push_str(&s[i].to_string());
            Ok(())
        }

        fn traced_successors(s: &Self::St, f: &mut dyn FnMut(u32, &Self::St)) {
            if s[0] < TREE_LEVELS {
                f(0, &[s[0] + 1, 2 * s[1]]);
                f(1, &[s[0] + 1, 2 * s[1] + 1]);
            }
        }

        fn ordered_builds(s: &Self::St, visit: &mut dyn FnMut(OrderedBuild<'_, Self::St>) -> bool) -> OrderedWalk {
            let mut count = 0;
            if s[0] < TREE_LEVELS {
                for (slot, state) in [[s[0] + 1, 2 * s[1]], [s[0] + 1, 2 * s[1] + 1]].iter().enumerate() {
                    count += 1;
                    if visit(OrderedBuild { slot: slot as u32, copies: 1, cursor: &[], outcome: BuildOutcome::Kept, state }) {
                        break;
                    }
                }
            }
            OrderedWalk::Walked(count)
        }

        fn traced_pruned(_: &Self::St, _: &mut dyn FnMut(u32, u32, &[u64])) {}

        fn decode_pruned_var(_: &Self::St, _: u32, _: &[u64], _: usize) -> Result<crate::trace::Val> {
            unreachable!()
        }

        fn decode_init_pruned_var(_: usize, _: usize) -> Result<crate::trace::Val> {
            unreachable!()
        }

        fn fmt_pruned_var(_: &Self::St, _: u32, _: &[u64], _: usize, _: &mut String) -> Result<()> {
            unreachable!()
        }

        fn fmt_init_pruned_var(_: usize, _: usize, _: &mut String) -> Result<()> {
            unreachable!()
        }

        fn overflow_action(_: &Self::St, _: trace::PrunedChecks) -> Option<OverflowAction> {
            None
        }

        fn decode_overflow_var(_: &Self::St, _: trace::PrunedChecks, _: usize) -> Result<crate::trace::Val> {
            unreachable!()
        }
    }

    /// (distinct, generated_all, depth) of a run's JSON
    fn tree_counts(v: &Value) -> (u64, u64, u64) {
        (v["distinct"].as_u64().unwrap(), v["generated_all"].as_u64().unwrap(), v["depth"].as_u64().unwrap())
    }

    #[test]
    fn wide_keys_keep_apart_states_whose_64_bit_fingerprints_collide() {
        let _runtime = crate::rt::test_support::runtime_alone();
        let (narrow, wider) = (args("collide_mock"), GenArgs { fp128: true, ..args("collide_mock") });
        // a 64-bit run keeps one state of each colliding pair: the root and one child a level,
        // each generating two successors; 128 bits keep all 2^7 - 1 nodes of the tree
        let plain = (TREE_LEVELS + 1, 1 + 2 * TREE_LEVELS, TREE_LEVELS + 1);
        let wide = ((1 << (TREE_LEVELS + 1)) - 1, (1 << (TREE_LEVELS + 1)) - 1, TREE_LEVELS + 1);
        for threads in [1, 4] {
            let v = breadth_first(&narrow, threads).run::<Collide<false>>().unwrap();
            assert_eq!(tree_counts(&v), plain, "64-bit, {threads} threads");
            let v = breadth_first(&wider, threads).run::<Collide<false>>().unwrap();
            assert_eq!(tree_counts(&v), wide, "128-bit, {threads} threads");
        }
    }

    #[test]
    fn wide_keys_reach_and_trace_a_violation_behind_a_collision() {
        let _runtime = crate::rt::test_support::runtime_alone();
        let (narrow, wider) = (args("collide_mock"), GenArgs { fp128: true, ..args("collide_mock") });
        for threads in [1, 4] {
            // the 64-bit run keeps the even child of each pair, so it never meets the violation
            let v = breadth_first(&narrow, threads).run::<Collide<true>>().unwrap();
            assert_eq!(tree_counts(&v), (TREE_LEVELS + 1, 1 + 2 * TREE_LEVELS, TREE_LEVELS + 1), "{threads} threads");
            let e = breadth_first(&wider, threads).run::<Collide<true>>().unwrap_err();
            let stop = e.downcast_ref::<Stopped>().unwrap_or_else(|| panic!("{threads} threads: expected Stopped, got {e:#}"));
            assert_eq!(stop.cause, Cause::Invariant { code: 1, failure: InvFailure::Violated("Inv") }, "{threads} threads");
            // the behavior to it runs through the odd child at every level, each of which
            // collides with its even sibling on 64 bits
            let text = &stop.rendered().expect("a trace").text;
            let want: String = (0..=TREE_LEVELS)
                .map(|a| {
                    let action = if a == 0 { "Initial predicate" } else { "Step" };
                    format!("State {}: <{action}>\n/\\ a = {a}\n/\\ b = {}\n", a + 1, (1u64 << a) - 1)
                })
                .collect::<Vec<_>>()
                .join("\n");
            assert_eq!(text.trim_end(), format!("Error: Invariant Inv is violated.\nError: The behavior up to this point is:\n{want}").trim_end(), "{threads} threads");
        }
    }

    // Run the stalled publisher at the reader's first zero load. Only this
    // test thread has a pending key, so other table tests can run in parallel.
    thread_local! {
        static STALLED: std::cell::Cell<Option<Fp128>> = const { std::cell::Cell::new(None) };
    }

    pub(super) fn resume_publisher(words: &[AtomicU64], at: usize) {
        if let Some(key) = STALLED.take() {
            FpTable::publish(words, at, key);
        }
    }

    #[test]
    fn fp_publish_schedule() {
        let key = Fp128 { lo: 7, hi: 11 };
        let collision = Fp128 { hi: 12, ..key };
        for contender in [key, collision] {
            let table = FpTable::new(2, None).unwrap();
            let words = &table.words;
            assert_eq!(words[0].compare_exchange(0, key.lo, Ordering::Relaxed, Ordering::Relaxed), Ok(0));
            STALLED.set(Some(key));
            let outcome = table.insert(contender);
            assert_eq!(STALLED.take(), None);
            assert_eq!(outcome, if contender == key { Inserted::Present(0) } else { Inserted::Added(1) });
            assert_eq!(table.insert(key), Inserted::Present(0));
            assert_eq!(table.insert(collision), if contender == key { Inserted::Added(1) } else { Inserted::Present(1) });
            assert_eq!(table.insert(Fp128 { hi: 13, ..key }), Inserted::Full);
            assert_eq!(table.key_at(0), Some(key));
            assert_eq!(table.key_at(1), Some(collision));
        }
    }

    #[test]
    fn skipping_an_unpublished_high_word_duplicates_the_key() {
        let table = FpTable::<Fp128>::new(2, None).unwrap();
        let key = Fp128 { lo: 7, hi: 11 };
        let words = &table.words;
        assert_eq!(words[0].compare_exchange(0, key.lo, Ordering::Relaxed, Ordering::Relaxed), Ok(0));
        // Inject a one-shot comparison. Treating zero as a mismatch lets
        // the competing insert claim the next slot before publication.
        if words[0].load(Ordering::Relaxed) == key.lo && words[1].load(Ordering::Relaxed) != key.hi {
            assert_eq!(words[2].compare_exchange(0, key.lo, Ordering::Relaxed, Ordering::Relaxed), Ok(0));
            FpTable::publish(words, 2, key);
        }
        FpTable::publish(words, 0, key);
        assert_eq!([table.key_at(0), table.key_at(1)], [Some(key); 2]);
        assert_eq!(table.insert(Fp128 { hi: 12, ..key }), Inserted::Full);
    }

    #[test]
    fn a_wide_table_adds_each_key_once_across_racing_inserts() {
        let _runtime = crate::rt::test_support::runtime_alone();
        type M = Collide<false>;
        // 4096 keys in 2048 pairs sharing a low word, inserted twice over by 8 threads in
        // different orders into a table with room for 8192
        let keys: Vec<Fp128> = (0..4096u64).map(|i| Fp128 { lo: (i >> 1) + 1, hi: i.rotate_left(17) | 1 }).collect();
        let table = FpTable::<Fp128>::new(8192, slot_hash::<M>()).unwrap();
        let added = std::sync::atomic::AtomicU64::new(0);
        std::thread::scope(|sc| {
            for t in 0..8u64 {
                let (keys, table, added) = (&keys, &table, &added);
                sc.spawn(move || {
                    for j in 0..keys.len() as u64 {
                        let k = keys[((j * 2_654_435_761 + t * 977) % keys.len() as u64) as usize];
                        match table.insert(k) {
                            Inserted::Added(_) => {
                                added.fetch_add(1, Ordering::Relaxed);
                            }
                            Inserted::Present(_) => {}
                            Inserted::Full => panic!("the table has room for every key"),
                        }
                    }
                });
            }
        });
        assert_eq!(added.into_inner(), 4096);
        let mut held: Vec<Fp128> = (0..8192).filter_map(|i| table.key_at(i)).collect();
        held.sort_unstable();
        let mut want = keys.clone();
        want.sort_unstable();
        assert_eq!(held, want);
        for &k in &keys {
            assert!(table.find_slot(k).is_some());
        }
        // a key that shares a held key's low word but not its high one is absent
        assert_eq!(table.find_slot(Fp128 { lo: 1, hi: 7 }), None);
    }
}
