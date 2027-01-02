//! How a model whose code this process holds runs under the search: its facts ([`ModelFacts`])
//! and its code ([`CompiledCode`]), installed for one run alone ([`claim_alone`],
//! [`conform_alone`])
//!
//! Code compiled in this process is built with this crate, so the compiler checks what such a
//! model provides. A model library is decoded into the same facts and code as it is opened
//! (`model_abi`), whichever version of the C ABI it was built against, so nothing here reads a
//! version number. The facts are parsed once, before any of the code runs, and only the
//! functions every state passes through are raw entry points ([`Entry`])

use std::collections::{HashMap, HashSet};
use std::fmt::Display;
use std::sync::atomic::{AtomicBool, AtomicPtr, Ordering};
use std::sync::{Arc, Mutex, OnceLock};
use std::time::Duration;

use color_eyre::eyre::{Result, ensure, eyre};

use crate::HostStop;
use crate::generated::{
    Answer, ArenaUnanswered, BuildOutcome, GenSink, InitReplay, InitStop, LiveCheck, LiveMeta, LiveSolution, ModelCode,
    NextOverflow, OrderedBuild, OrderedWalk, OverflowAction, Spec, SpecMeta, Wide, WithModel,
};
use crate::trace;
use warpspec_abi::{INV_EVAL_ERROR, INV_OVERFLOW, MAX_WORDS, NO_SLOT, PRUNED_TRUNCATED, WIDTHS};

/// A property conjunct checked on one atom: a state atom on the initial states, or a step atom
/// on every step
#[derive(Clone, Debug)]
pub struct PropertyAtom {
    pub property: String,
    pub atom: u32,
}

/// One fairness constraint: `WF` or `SF` (`strong`) of an action, by the state atom for
/// `ENABLED <<A>>_v` and the step atom for `<<A>>_v`
#[derive(Clone, Copy, Debug)]
pub struct Fairness {
    pub strong: bool,
    pub enabled_atom: u32,
    pub step_atom: u32,
}

/// A tableau node: whether it is initial, its literals (`atom << 2 | step << 1 | positive`)
/// and the nodes it leads to
#[derive(Clone, Debug)]
pub struct TableauNode {
    pub initial: bool,
    pub literals: Vec<u32>,
    pub successors: Vec<u32>,
}

/// One liveness check: the property, its tableau and the tableau's acceptance sets of nodes
#[derive(Clone, Debug)]
pub struct LivenessCheck {
    pub property: String,
    pub nodes: Vec<TableauNode>,
    pub accepting: Vec<Vec<u32>>,
}

/// One TLC liveness solution: its `checkAction` entries (`atom << 1 | step`), its `checkState`
/// state atoms, and its tableau nodes (the first `init_nodes` initial), each an ordered list of
/// state literals `atom << 1 | positive`
#[derive(Clone, Debug)]
pub struct Solution {
    pub action: Vec<u32>,
    pub state: Vec<u32>,
    pub init_nodes: usize,
    pub nodes: Vec<Vec<u32>>,
}

/// The tables the cfg's PROPERTIES need
#[derive(Clone, Debug)]
pub struct LivenessFacts {
    pub state_atoms: u32,
    pub step_atoms: u32,
    /// Labels of the state atoms, then the step atoms
    pub atom_names: Vec<String>,
    pub fairness: Vec<Fairness>,
    /// Conjuncts checked on the initial states, by state atom
    pub init: Vec<PropertyAtom>,
    /// `[][A]_v` conjuncts checked on every step, by step atom
    pub action: Vec<PropertyAtom>,
    pub checks: Vec<LivenessCheck>,
    /// TLC's liveness solutions in evaluation order
    pub solutions: Vec<Solution>,
    /// Under a VIEW, the state atoms the tableaux read, which TLC tests on each successor as
    /// Next generates it rather than on the state its VIEW stands for. None when the model
    /// cannot say which they are, so its liveness under a VIEW goes unchecked
    pub tableau_atoms: Option<Vec<u32>>,
    /// Each check's accepting sink node, `u32::MAX` for none; empty when no check has one
    pub safety_sinks: Vec<u32>,
}

/// What a model is, beside its code
#[derive(Clone, Debug)]
pub struct ModelFacts {
    pub name: String,
    /// The model's own 64-bit words per state
    pub words: usize,
    /// The cfg's CHECK_DEADLOCK
    pub check_deadlock: bool,
    /// Whether `fingerprint` reduces by the cfg's SYMMETRY
    pub symmetry: bool,
    /// Whether `fingerprint` hashes the cfg's VIEW, so one fingerprint can stand for several
    /// states
    pub view: bool,
    /// Init's states that satisfy the CONSTRAINT, `words` words each
    pub init: Vec<u64>,
    /// Init's states as TLC counts them generated, before the CONSTRAINT
    pub init_generated: u64,
    pub init_order: InitOrder,
    /// Where TLC stops computing the initial states, after the last of `init`
    pub init_stop: Option<InitStop>,
    /// Initial states the search checks without a key
    pub unkeyed_init: Vec<warpspec_abi::wire::claim::UnkeyedInit>,
    /// The state variables, as `decode_var` numbers them
    pub var_names: Vec<String>,
    /// The TLC action of each slot
    pub slot_names: Vec<String>,
    /// TLC's action of each slot, in the order it evaluates them. None when the model cannot
    /// tell them apart; its ordered walk then names no slot ([`NO_SLOT`])
    pub actions: Option<Vec<u32>>,
    /// Whether `traced_successors` visits each copy of a successor, rather than each build once
    pub traces_copies: bool,
    /// The invariants, in the order `invariants_hold` checks them
    pub invariant_names: Vec<String>,
    /// Whether `invariants_hold` fails with one code only
    pub inv_one_code: bool,
    /// Used bits of the one packed word that is each state's own key, 0 for a model with
    /// another key
    pub dense_key_bits: u32,
    /// The checks on the states CONSTRAINT or ACTION_CONSTRAINT prunes
    pub pruned: PrunedFacts,
    /// For a model that calls the checker's runtime ([`crate::rt`])
    pub runtime: Option<ModelRuntime>,
    /// None when the cfg's PROPERTIES need no tables
    pub liveness: Option<LivenessFacts>,
}

/// What the host needs to know of a model that calls the checker's runtime
#[derive(Clone, Debug)]
pub struct ModelRuntime {
    /// The search runs on one worker, as the model writes TLC's registers or draws as it
    /// searches; Init's writes, and the search's reads and prints, leave it false
    pub one_worker: bool,
    /// The search prints with Print or PrintT, so one worker checks in TLC's order; Init's
    /// prints alone leave it false
    pub prints: bool,
    /// None when the model cannot separate recovery effects from checks
    pub recovery: Option<RecoveryFacts>,
}

/// Runtime operations visible when TLC recovers a behavior
#[derive(Clone, Debug)]
pub struct RecoveryFacts {
    /// Number of register seeds recorded before Init
    pub seeds: usize,
    /// Whether Init reads registers instead of producing fixed values
    pub init_reads: bool,
    /// Last effect number through each slot's action; empty for a pure Next
    pub through: Vec<u32>,
}

/// How Init's states and the effects Init has are ordered
#[derive(Clone, Debug)]
pub enum InitOrder {
    /// The place in Init's order of each of `init`'s states, then of each of Init's pruned
    /// failures; empty when the places are their own indices. Each effect of
    /// [`CompiledCode::start_runtime`] carries the place it follows
    Placed(Vec<u32>),
    /// Every effect comes before the first check, and the kept states before the pruned ones
    EffectsFirst,
}

/// Whether a model checks the states its CONSTRAINT or ACTION_CONSTRAINT prunes, as TLC does
#[derive(Clone, Debug)]
pub enum PrunedFacts {
    /// Nothing TLC checks can fail on a pruned state, so the model makes no such check
    NotNeeded,
    /// The code checks pruned successors, and these are the failures of Init's pruned states,
    /// one code each
    Checked { init_codes: Vec<u32> },
    /// The model does not say that its code checks them, so a run that prunes a state TLC
    /// checks has no verdict
    Skipped,
}

/// `invariants_hold(s)` and `fingerprint`'s argument: one state of the model's words
pub type InvariantsFn = unsafe extern "C" fn(*const u64) -> u32;
/// `invariant_failed(s, k)`: as [`InvariantsFn`], checking invariant `k` from 1 alone
pub type InvariantFailedFn = unsafe extern "C" fn(*const u64, u32) -> u32;
/// `fingerprint(s)`, never 0
pub type FingerprintFn = unsafe extern "C" fn(*const u64) -> u64;
/// `live_state(s, init, out)`
pub type LiveStateFn = unsafe extern "C" fn(*const u64, bool, *mut u64) -> u32;
/// `live_step(s, t, real, out)`
pub type LiveStepFn = unsafe extern "C" fn(*const u64, *const u64, bool, *mut u64) -> u32;
/// `live_init(s, out)` and `live_tableau(s, out)`
pub type LiveAtomsFn = unsafe extern "C" fn(*const u64, *mut u64) -> u32;
/// `live_step_fault(s, t)`
pub type StepFaultFn = unsafe extern "C" fn(*const u64, *const u64) -> u32;
/// `live_atom_fault(s, t, k)`
pub type AtomFaultFn = unsafe extern "C" fn(*const u64, *const u64, u32) -> u32;

/// The functions a search calls on every state, as native code
#[derive(Clone, Copy, Debug)]
pub struct Entry {
    /// 0 when every invariant holds, else the code of the first that fails
    pub invariants_hold: InvariantsFn,
    /// Checks one invariant alone, for `--continue`; without it only the first failure is known
    pub invariant_failed: Option<InvariantFailedFn>,
    pub fingerprint: FingerprintFn,
    /// A second hash, for a search keyed on 128 bits
    pub fingerprint_hi: Option<FingerprintFn>,
    /// Present exactly when the model has [`LivenessFacts`]
    pub liveness: Option<LiveEntry>,
}

/// The liveness atoms' functions. Each sets the bits of the atoms that hold and returns 0, or
/// 1 + the index of an atom whose evaluation failed
#[derive(Clone, Copy, Debug)]
pub struct LiveEntry {
    pub state: LiveStateFn,
    pub step: LiveStepFn,
    /// The PROPERTIES' initial predicates alone
    pub init: Option<LiveAtomsFn>,
    /// The state atoms the tableaux read alone, which a model with a VIEW that has any needs
    pub tableau: Option<LiveAtomsFn>,
    /// The `FAULT_*` code of the first check that fails among the `[][A]_v` conjuncts, or 0
    pub step_fault: Option<StepFaultFn>,
    /// The `FAULT_*` code of the first check that fails in one atom, or 0
    pub atom_fault: Option<AtomFaultFn>,
}

/// A run of complete states or a single event, in the order Next generates them
#[derive(Clone, Copy, Debug)]
pub enum SuccessorChunk<'a> {
    /// Consecutive kept states, each the model's width
    Kept(&'a [u64]),
    /// The constraint discarded a candidate
    Constrained,
    /// A value left its encoding, or evaluating it raised an error
    Overflow,
    /// A check failed on a pruned candidate, with this code
    Pruned(u32),
}

/// The interned-value arena of a model whose states hold handles into it
pub trait ModelArena {
    /// The arena's bytes, which preserve every handle
    fn export(&self) -> std::result::Result<Vec<u8>, ArenaUnanswered>;
    /// Restores a snapshot, which fails once the model has used its arena
    fn install(&self, bytes: &[u8]) -> std::result::Result<(), String>;
    /// Why an operation the model asked of its arena got neither a value nor TLC's error
    fn unanswered(&self) -> Option<ArenaUnanswered>;
}

/// The code of a model compiled in this process. Every state it is passed holds the
/// [`ModelFacts::words`] words of the model's own states
///
/// # Safety
/// The functions [`CompiledCode::entry`] returns must be callable from any thread while `self`
/// lives, each with pointers to readable states of the model's words, and with an `out` of a
/// word per 64 atoms; and must match the signature's documented result
pub unsafe trait CompiledCode: Send + Sync {
    /// The functions a search calls on every state
    fn entry(&self) -> Entry;
    /// Calls `deliver` with each successor of `s` in the order Next generates them. A panic in
    /// `deliver` must reach the caller once no compiled frame remains on the stack
    fn successors(&self, s: &[u64], deliver: &mut dyn FnMut(SuccessorChunk<'_>));
    /// Calls `visit` with each kept successor of `s` and the slot that built it
    fn traced_successors(&self, s: &[u64], visit: &mut dyn FnMut(u32, &[u64])) -> Result<()>;
    /// Calls `visit` with every enabled build of `s` in `successors`' order until it returns
    /// true. Where the model cannot tell its actions apart ([`ModelFacts::actions`]), each build
    /// names [`NO_SLOT`] and its cursor is its place among them
    fn ordered_builds(&self, s: &[u64], visit: &mut dyn FnMut(OrderedBuild<'_, [u64]>) -> bool) -> OrderedWalk;
    /// Calls `visit` with the slot, failure code and starting cursor of each pruned successor
    /// of `s` that fails a check
    fn traced_pruned(&self, s: &[u64], visit: &mut dyn FnMut(u32, u32, &[u64])) -> Result<()>;
    /// The first build of `s` that failed, or, where `truncated`, whose pruned successor its
    /// slot cut short. Called only where `successors` reported one
    fn first_failure(&self, s: &[u64], truncated: bool) -> Result<OverflowAction>;
    /// The first build of `s` that failed in Next itself, or whose pruned successor its slot
    /// cut short
    fn first_next_failure(&self, s: &[u64]) -> Result<NextOverflow>;
    /// Variable `var` of `s`
    fn decode_var(&self, s: &[u64], var: usize, out: &mut ValueWriter) -> Result<()>;
    /// Variable `var` of the pruned successor `slot` builds from `s` with its cursor at `it`
    fn decode_pruned_var(&self, s: &[u64], slot: u32, it: &[u64], var: usize, out: &mut ValueWriter) -> Result<()>;
    /// Variable `var` of Init's pruned failure `j`
    fn decode_init_pruned_var(&self, j: usize, var: usize, out: &mut ValueWriter) -> Result<()>;
    /// Variable `var` of the successor whose CONSTRAINT or ACTION_CONSTRAINT stopped the build
    /// [`CompiledCode::first_failure`] names from `s`
    fn decode_failed_var(&self, s: &[u64], var: usize, out: &mut ValueWriter) -> Result<()>;
    /// The model's arena, when its states hold handles into one
    fn arena(&self) -> Option<&dyn ModelArena>;
    /// Replays what Init printed and set, called only for a model with a [`ModelRuntime`]
    fn start_runtime(&self);
    /// What the code could not say of a run that turned out to need it, so that nothing proves
    /// the run's answer is TLC's
    fn unproven(&self) -> Option<String> {
        None
    }
    /// How long the code has compiled more of itself since it was loaded, which is no part of a
    /// search that waited for it
    fn compiled_on_demand(&self) -> Duration {
        Duration::ZERO
    }
}

/// Builds a decoded value from its parts, depth first, keeping one copy of each distinct text
/// for the life of the process as a generated model's names are
#[derive(Default)]
pub struct ValueWriter(trace::Builder);

impl ValueWriter {
    pub fn int(&mut self, v: i64) {
        self.0.int(v);
    }

    pub fn boolean(&mut self, v: bool) {
        self.0.boolean(v);
    }

    pub fn string(&mut self, s: &str) {
        self.0.string(intern(s));
    }

    pub fn model_value(&mut self, name: &str) {
        self.0.model_value(intern(name));
    }

    /// Starts a compound value; a function's members follow as key, then value
    pub fn open(&mut self, kind: trace::Kind) {
        self.0.open(kind);
    }

    /// Names the record field whose value follows
    pub fn field(&mut self, name: &str) {
        self.0.field(intern(name));
    }

    /// Ends the innermost compound value
    pub fn close(&mut self) {
        self.0.close();
    }

    /// The value written, once every compound value is closed
    pub fn finish(self) -> Result<trace::Val> {
        self.0.finish()
    }
}

/// Whether a run had to skip a check TLC makes, for a model that does not say its code makes
/// them ([`PrunedFacts::Skipped`])
enum PrunedGap {
    /// No check is missing: the code makes each one, or TLC makes none on a pruned state
    Closed,
    /// Set once the run prunes a state TLC checks
    Open(AtomicBool),
}

impl PrunedGap {
    /// Records that the run pruned a state
    #[inline]
    fn pruned(&self) {
        if let Self::Open(met) = self
            && !met.load(Ordering::Relaxed)
        {
            met.store(true, Ordering::Relaxed);
        }
    }

    fn refusal(&self, model: &str) -> Option<HostStop> {
        match self {
            Self::Open(met) if met.load(Ordering::Relaxed) => Some(HostStop::untold(format!(
                "model {model} prunes states with its CONSTRAINT or ACTION_CONSTRAINT and does not say that it checks them, as TLC does, so no verdict follows from its search"
            ))),
            Self::Open(_) | Self::Closed => None,
        }
    }
}

/// A model with its facts parsed: what the drivers' `DynamicSpec` reads
struct Loaded {
    facts: Arc<ModelFacts>,
    code: Arc<dyn CompiledCode>,
    entry: Entry,
    meta: &'static SpecMeta,
    gap: PrunedGap,
    /// Init's states padded to each width a `DynamicSpec` asked for. Each list stays where it is
    /// until the model is freed, as the drivers borrow it for the whole session
    padded: Mutex<HashMap<usize, Arc<Vec<u64>>>>,
}

/// The installed model; a process runs one at a time
static CURRENT: AtomicPtr<Loaded> = AtomicPtr::new(std::ptr::null_mut());

#[inline]
fn current() -> &'static Loaded {
    let p = CURRENT.load(Ordering::Acquire);
    assert!(!p.is_null(), "no compiled model is installed");
    // SAFETY: an installed `Loaded` is freed only once its session's search and threads ended
    unsafe { &*p }
}

fn dynamic_arena(l: &Loaded) -> &dyn ModelArena {
    l.code.arena().unwrap_or_else(|| fault(l, "a checkpoint asked for the arena of a model without one"))
}

/// `InternHooks::export` of the installed model
fn dynamic_export() -> std::result::Result<Vec<u8>, ArenaUnanswered> {
    dynamic_arena(current()).export()
}

/// `InternHooks::install` of the installed model
fn dynamic_install(bytes: &[u8]) -> std::result::Result<(), String> {
    dynamic_arena(current()).install(bytes)
}

/// `InternHooks::unanswered` of the installed model
fn dynamic_unanswered() -> Option<ArenaUnanswered> {
    dynamic_arena(current()).unanswered()
}

/// `RuntimeMeta::start` of the installed model
fn dynamic_start() {
    current().code.start_runtime();
}

/// The checker's runtime as a new process has it: no register set, no Init effect pending,
/// level 0 and nothing muted
fn fresh_runtime() {
    crate::rt::begin();
    crate::rt::set_level(0);
}

/// The installed model, for a driver that runs it at width `W`
#[inline]
fn model<const W: usize>() -> &'static Loaded {
    let l = current();
    assert!(l.facts.words <= W, "compiled model {} has {}-word states, past the {W} words this driver runs", l.meta.name, l.facts.words);
    l
}

/// Stops the run on a model whose code broke its contract
fn fault(l: &Loaded, what: impl Display) -> ! {
    panic!("compiled model {}: {what}", l.meta.name)
}

/// A callback's answer, or the run stopped with its error
fn answered<T>(l: &Loaded, what: &str, r: Result<T>) -> T {
    r.unwrap_or_else(|e| fault(l, format_args!("{what} failed: {e:#}")))
}

/// Held while a model is installed, so no search ever runs a model another thread installed
static SESSION: Mutex<()> = Mutex::new(());

/// A state width the drivers run: `words` from 1 to [`MAX_WORDS`], and the width of the
/// `DynamicSpec` that runs it
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Width {
    words: usize,
    driver: usize,
}

/// A state width no driver runs
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WidthRefusal {
    /// The words of the refused state
    pub words: usize,
}

impl Display for WidthRefusal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "a state of {} words; the CPU drivers take 1 to {MAX_WORDS}", self.words)
    }
}

impl std::error::Error for WidthRefusal {}

impl Width {
    /// The width of a `words`-word state, or the refusal of one no driver runs
    pub fn of(words: usize) -> std::result::Result<Self, WidthRefusal> {
        match WIDTHS.iter().copied().find(|&w| w >= words) {
            Some(driver) if words > 0 => Ok(Self { words, driver }),
            _ => Err(WidthRefusal { words }),
        }
    }

    /// The model's own words per state
    pub fn words(self) -> usize {
        self.words
    }

    /// The width of the driver that runs it, one of [`WIDTHS`]
    pub fn driver(self) -> usize {
        self.driver
    }
}

/// Clears the checker's runtime as a session ends, a panic included
struct Cleared;

impl Drop for Cleared {
    fn drop(&mut self) {
        fresh_runtime();
    }
}

/// Uninstalls the session's model as the session ends, a panic included, and frees it with the
/// initial states padded for its drivers: the search has returned and its threads have ended,
/// so nothing borrows them. The model's `SpecMeta` and the names it interned stay, as
/// `Spec::meta` hands them out as `&'static`
struct Installed(*mut Loaded);

impl Drop for Installed {
    fn drop(&mut self) {
        CURRENT.store(std::ptr::null_mut(), Ordering::Release);
        // SAFETY: `self.0` came from `Box::into_raw` in `session` and is no longer current
        drop(unsafe { Box::from_raw(self.0) });
    }
}

/// A model to install: what it is, its code, and which code that is
pub(crate) struct Model {
    pub(crate) facts: Arc<ModelFacts>,
    pub(crate) code: Arc<dyn CompiledCode>,
    pub(crate) identity: ModelCode,
}

/// The PROPERTIES a run checks
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Properties {
    Checked,
    Skipped,
}

/// Runs the claim search `request` over the model of `facts` and `code`, installed for this
/// call alone: no other search runs a compiled model in this process meanwhile, and the model
/// is uninstalled and the checker's runtime cleared once it ends, so two calls share nothing but
/// the interned names
pub fn claim_alone(facts: Arc<ModelFacts>, code: Arc<dyn CompiledCode>, request: &warpspec_abi::wire::claim::Request, storage: &crate::Storage) -> Result<crate::HostExit> {
    run_alone(installed(facts, code), Properties::Checked, crate::generated::ClaimSearch { model: request.model.as_str(), request, storage })?
}

/// Matches a log with the model installed only for the duration of this call
pub fn conform_alone(facts: Arc<ModelFacts>, code: Arc<dyn CompiledCode>, log: crate::conform::Match<'_>) -> Result<serde_json::Value> {
    crate::conform::reply(run_alone(installed(facts, code), Properties::Checked, crate::generated::Settled(log))?)
}

fn installed(facts: Arc<ModelFacts>, code: Arc<dyn CompiledCode>) -> impl FnOnce() -> Result<Model> {
    || Ok(Model { facts, code, identity: ModelCode::Installed })
}

/// Runs `run` on the model `open` gives, at the narrowest driver that holds it
pub(crate) fn run_alone<F: WithModel<Out: Answer>>(open: impl FnOnce() -> Result<Model>, properties: Properties, run: F) -> Result<F::Out> {
    session(open, properties, |width| Ok(with_width!(width.driver, P, run.run::<P>())))
}

/// [`run_alone`] keyed on 128-bit fingerprints. Its drivers are compiled for the powers of two
/// alone, the words past the model's own zero as at any wider width
#[cfg(feature = "dynamic")]
pub(crate) fn run_alone_wide<F: WithModel<Out: Answer>>(open: impl FnOnce() -> Result<Model>, properties: Properties, run: F) -> Result<F::Out> {
    fn wide<P: Spec, F: WithModel>(run: F) -> Result<F::Out> {
        P::fp128_support()?;
        Ok(run.run::<Wide<P>>())
    }
    session(open, properties, |width| with_wide_width!(width.words.next_power_of_two(), P, wide::<P, F>(run)))
}

/// Runs `run` with the model `open` gives installed, which nothing else in the process may
/// replace meanwhile. `open` runs once the checker's runtime is fresh, as evaluating Init may
/// use it
fn session<T: Answer>(open: impl FnOnce() -> Result<Model>, properties: Properties, run: impl FnOnce(Width) -> Result<T>) -> Result<T> {
    // a panicked session left nothing installed, so its lock is taken over
    let _alone = SESSION.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
    fresh_runtime();
    let _cleared = Cleared;
    let model = open()?;
    let width = Width::of(model.facts.words)?;
    let installed = Installed(Box::into_raw(Box::new(load(model, properties)?)));
    CURRENT.store(installed.0, Ordering::Release);
    // a state Init pruned is reason enough to search nothing
    if let Some(why) = withheld() {
        return Err(why.into());
    }
    let out = run(width)?;
    Ok(match withheld() {
        Some(why) => out.withheld(why.into()),
        None => out,
    })
}

/// Why the installed model's run has no verdict, once it skipped a check TLC makes or needed
/// what its code cannot say
pub(crate) fn withheld() -> Option<HostStop> {
    let l = current();
    let unproven = || l.code.unproven().map(|why| HostStop::untold(format!("model {}: {why}", l.meta.name)));
    l.gap.refusal(l.meta.name).or_else(unproven)
}

/// One copy of each distinct string a model hands the host, which the drivers keep as
/// `&'static str` like a generated model's names
pub fn intern(s: &str) -> &'static str {
    static SEEN: OnceLock<Mutex<HashSet<&'static str>>> = OnceLock::new();
    let mut seen = SEEN.get_or_init(Default::default).lock().unwrap_or_else(|e| e.into_inner());
    if let Some(&s) = seen.get(s) {
        return s;
    }
    let s: &'static str = String::leak(s.to_owned());
    seen.insert(s);
    s
}

fn names(names: &[String]) -> &'static [&'static str] {
    Vec::leak(names.iter().map(|n| intern(n)).collect())
}

fn kept<T: Clone>(items: &[T]) -> &'static [T] {
    Vec::leak(items.to_vec())
}

/// Parses a model's facts into what the drivers read
fn load(model: Model, properties: Properties) -> Result<Loaded> {
    let Model { facts, code, identity } = model;
    let f = &*facts;
    let entry = code.entry();
    ensure!(f.init.len().is_multiple_of(f.words), "{} words of initial states, which are {} words each", f.init.len(), f.words);
    ensure!(f.view || f.init_stop != Some(InitStop::View), "an error evaluating the VIEW of an initial state, for a model without a VIEW");
    let actions = f.actions.as_deref().unwrap_or_default();
    if f.actions.is_some() {
        ensure!(actions.len() == f.slot_names.len(), "{} TLC actions for {} slots", actions.len(), f.slot_names.len());
        ensure!(actions.is_sorted() && actions.last() != Some(&NO_SLOT), "TLC actions are out of order");
    }
    ensure!(
        f.invariant_names.len() < (1usize << warpspec_abi::INV_TRAP_SHIFT),
        "{} invariants overlap the invariant code's flags",
        f.invariant_names.len()
    );
    let (pruned_checks, init_pruned) = match &f.pruned {
        PrunedFacts::NotNeeded | PrunedFacts::Skipped => (false, &[][..]),
        PrunedFacts::Checked { init_codes } => (true, init_codes.as_slice()),
    };
    // each code is parsed here, once, so the walks that read it later cannot meet an unknown one
    ensure!(
        init_pruned.iter().all(|&c| warpspec_abi::check_order::PrunedCheck::from_code(c).is_some()),
        "a failure of a pruned initial state has an unknown code"
    );
    let init_replay = match &f.init_order {
        InitOrder::Placed(at) => {
            let placed = f.init.len() / f.words + init_pruned.len();
            ensure!(at.is_empty() || at.len() == placed, "{} places in Init's order for {placed} initial states", at.len());
            InitReplay::Indexed(kept(at))
        }
        InitOrder::EffectsFirst => InitReplay::AllBeforeFirstCheck,
    };
    let live = match (&f.liveness, entry.liveness) {
        (Some(facts), Some(fns)) => {
            let live = parse_live(facts)?;
            // only a VIEW's graph tests the tableaux's atoms apart from the rest
            ensure!(
                !f.view || facts.tableau_atoms.as_ref().is_none_or(Vec::is_empty) || fns.tableau.is_some(),
                "the model checks liveness under its VIEW and its atoms do not test the tableaux's alone"
            );
            live
        }
        (None, None) => LiveMeta { on: false, state_atoms: 0, step_atoms: 0, atom_names: &[], fair: &[], init: &[], action: &[], checks: &[], tableau: Some(&[]), solutions: &[], safety_sinks: &[] },
        (Some(_), None) | (None, Some(_)) => return Err(eyre!("the liveness tables and the liveness atoms' code disagree")),
    };
    let runtime = match &f.runtime {
        Some(rt) => {
            let recovery = rt.recovery.as_ref().map(|r| {
                ensure!(r.through.is_empty() || r.through.len() == actions.len(), "recovery effects need one TLC action per slot");
                ensure!(
                    r.through.is_sorted() && r.through.windows(2).zip(actions.windows(2)).all(|(c, a)| a[0] != a[1] || c[0] == c[1]),
                    "inconsistent TLC action effect boundaries"
                );
                Ok(crate::rt::RecoveryEffects { seeds: r.seeds, init_reads: r.init_reads, through: kept(&r.through) })
            });
            Some(crate::rt::RuntimeMeta { one_worker: rt.one_worker, prints: rt.prints, recovery: recovery.transpose()?, start: dynamic_start })
        }
        None => None,
    };
    let meta: &'static SpecMeta = Box::leak(Box::new(SpecMeta {
        name: intern(&f.name),
        code: identity,
        runtime,
        check_deadlock: f.check_deadlock,
        symmetry: f.symmetry,
        init_generated: f.init_generated,
        init_error: f.init_stop,
        view: f.view,
        invariant_names: names(&f.invariant_names),
        inv_one_code: f.inv_one_code,
        dense_key_bits: f.dense_key_bits,
        var_names: names(&f.var_names),
        slot_names: names(&f.slot_names),
        tlc_action_ids: kept(actions),
        init_pruned: kept(init_pruned),
        init_replay,
        pruned_checks,
        live,
        intern: code.arena().map(|_| crate::generated::InternHooks { export: dynamic_export, install: dynamic_install, unanswered: dynamic_unanswered }),
        labels_each_copy: f.traces_copies,
    }));
    let checks_pruned = !meta.invariant_names.is_empty()
        || properties == Properties::Checked && !(meta.live.init.is_empty() && meta.live.action.is_empty());
    let gap = match f.pruned {
        PrunedFacts::Skipped if checks_pruned => PrunedGap::Open(AtomicBool::new(f.init_generated > (f.init.len() / f.words) as u64)),
        PrunedFacts::Skipped | PrunedFacts::NotNeeded | PrunedFacts::Checked { .. } => PrunedGap::Closed,
    };
    Ok(Loaded { facts, code, entry, meta, gap, padded: Mutex::new(HashMap::new()) })
}

fn parse_live(t: &LivenessFacts) -> Result<LiveMeta> {
    let (sa, ea) = (t.state_atoms as usize, t.step_atoms as usize);
    ensure!(sa < 1 << 30 && ea < 1 << 30, "{sa} state atoms and {ea} step atoms are too many");
    ensure!(t.atom_names.len() == sa + ea, "{} labels for {} atoms", t.atom_names.len(), sa + ea);
    let atom = |a: u32, step: bool, what: &str| -> Result<()> {
        let n = if step { ea } else { sa };
        ensure!((a as usize) < n, "{what} names {} atom {a} of {n}", if step { "step" } else { "state" });
        Ok(())
    };
    let fair = t
        .fairness
        .iter()
        .map(|f| {
            atom(f.enabled_atom, false, "fairness")?;
            atom(f.step_atom, true, "fairness")?;
            Ok((f.strong, f.enabled_atom, f.step_atom))
        })
        .collect::<Result<Vec<_>>>()?;
    let props = |ps: &[PropertyAtom], step: bool, what: &str| -> Result<&'static [(&'static str, u32)]> {
        let v = ps
            .iter()
            .map(|p| {
                atom(p.atom, step, what)?;
                Ok((intern(&p.property), p.atom))
            })
            .collect::<Result<Vec<_>>>()?;
        Ok(Vec::leak(v))
    };
    let init = props(&t.init, false, "init")?;
    let action = props(&t.action, true, "action")?;
    let mut checks: Vec<LiveCheck> = Vec::with_capacity(t.checks.len());
    for (k, c) in t.checks.iter().enumerate() {
        let what = format!("checks[{k}]");
        let len = c.nodes.len();
        let mut nodes = Vec::with_capacity(len);
        for n in &c.nodes {
            for &l in &n.literals {
                atom(l >> 2, l & 2 != 0, &what)?;
            }
            ensure!(n.successors.iter().all(|&q| (q as usize) < len), "{what}: a node leads to a node past its {len}");
            nodes.push((n.initial, kept(&n.literals), kept(&n.successors)));
        }
        ensure!(c.accepting.iter().flatten().all(|&q| (q as usize) < len), "{what}: an acceptance set names a node past its {len}");
        checks.push((intern(&c.property), Vec::leak(nodes), Vec::leak(c.accepting.iter().map(|a| kept(a)).collect())));
    }
    for &a in t.tableau_atoms.iter().flatten() {
        atom(a, false, "tableau_atoms")?;
    }
    let mut solutions: Vec<LiveSolution> = Vec::with_capacity(t.solutions.len());
    for (k, s) in t.solutions.iter().enumerate() {
        let what = format!("solutions[{k}]");
        for &entry in &s.action {
            atom(entry >> 1, entry & 1 != 0, &what)?;
        }
        for &a in &s.state {
            atom(a, false, &what)?;
        }
        for &lit in s.nodes.iter().flatten() {
            atom(lit >> 1, false, &what)?;
        }
        ensure!(s.init_nodes <= s.nodes.len(), "{what}: {} initial nodes past {} total nodes", s.init_nodes, s.nodes.len());
        solutions.push((kept(&s.action), kept(&s.state), s.init_nodes, Vec::leak(s.nodes.iter().map(|n| kept(n)).collect())));
    }
    ensure!(t.safety_sinks.is_empty() || t.safety_sinks.len() == checks.len(), "{} safety sinks for {} checks", t.safety_sinks.len(), checks.len());
    for ((k, &sink), (_, nodes, accept)) in t.safety_sinks.iter().enumerate().zip(&checks) {
        if sink == u32::MAX {
            continue;
        }
        let Some((_, lits, succ)) = nodes.get(sink as usize) else {
            return Err(eyre!("safety_sinks[{k}] {sink} past {} nodes", nodes.len()));
        };
        ensure!(lits.is_empty() && *succ == [sink], "safety_sinks[{k}] node {sink} is not a literal-free self-loop");
        ensure!(accept.iter().all(|acc| acc.contains(&sink)), "safety_sinks[{k}] node {sink} is not accepting");
        ensure!(nodes.iter().all(|(_, lits, _)| lits.iter().all(|&l| l & 2 == 0)), "safety_sinks[{k}] tableau contains a step literal");
    }
    Ok(LiveMeta {
        on: !checks.is_empty() || !init.is_empty() || !action.is_empty(),
        state_atoms: sa,
        step_atoms: ea,
        atom_names: names(&t.atom_names),
        fair: Vec::leak(fair),
        init,
        action,
        checks: Vec::leak(checks),
        tableau: t.tableau_atoms.as_deref().map(kept),
        solutions: Vec::leak(solutions),
        safety_sinks: kept(&t.safety_sinks),
    })
}

/// The installed model, run at width `W` ([`Width::driver`])
pub struct DynamicSpec<const W: usize>;

/// `words`, a model's own state, padded to `W` words
#[inline]
fn pad<const W: usize>(words: &[u64]) -> [u64; W] {
    match <[u64; W]>::try_from(words) {
        Ok(s) => s,
        Err(_) => {
            let mut s = [0u64; W];
            s[..words.len()].copy_from_slice(words);
            s
        }
    }
}

/// The ordered walk over `s` with each build's state at width `W`, refusing a build no walk
/// makes
fn walk_builds<const W: usize>(s: &[u64; W], mut visit: impl FnMut(OrderedBuild<'_, [u64; W]>) -> bool) -> OrderedWalk {
    let l = model::<W>();
    let words = l.facts.words;
    let mut malformed = false;
    let walked = l.code.ordered_builds(&s[..words], &mut |b| {
        malformed |= b.copies == 0 || l.meta.build_action(b.slot).is_none() || b.state.len() != words;
        if matches!(b.outcome, BuildOutcome::Pruned { .. }) {
            l.gap.pruned();
        }
        malformed || visit(OrderedBuild { slot: b.slot, copies: b.copies, cursor: b.cursor, outcome: b.outcome, state: &pad(b.state) })
    });
    if malformed { OrderedWalk::Malformed } else { walked }
}

fn decoded(l: &Loaded, var: usize, decode: impl FnOnce(&mut ValueWriter) -> Result<()>) -> Result<trace::Val> {
    let mut out = ValueWriter::default();
    decode(&mut out).map_err(|e| e.wrap_err(format!("compiled model {} failed to decode variable {var}", l.meta.name)))?;
    out.finish()
}

impl<const W: usize> Spec for DynamicSpec<W> {
    const W: usize = W;
    type St = [u64; W];

    fn words() -> usize {
        model::<W>().facts.words
    }

    #[inline]
    fn meta() -> &'static SpecMeta {
        current().meta
    }

    fn compiled_on_demand() -> Duration {
        current().code.compiled_on_demand()
    }

    fn unkeyed_init() -> Vec<warpspec_abi::wire::claim::UnkeyedInit> {
        current().facts.unkeyed_init.clone()
    }

    fn init() -> &'static [[u64; W]] {
        let l = model::<W>();
        let words = l.facts.words;
        let mut padded = l.padded.lock().unwrap_or_else(|e| e.into_inner());
        let flat = Arc::as_ptr(padded.entry(W).or_insert_with(|| {
            let mut v = vec![0u64; l.facts.init.len() / words * W];
            for (dst, src) in v.as_chunks_mut::<W>().0.iter_mut().zip(l.facts.init.chunks_exact(words)) {
                dst[..words].copy_from_slice(src);
            }
            Arc::new(v)
        }));
        // SAFETY: no entry of `padded` is changed or removed before the model is freed, once its
        // session's search and threads ended
        unsafe { &*flat }.as_chunks::<W>().0
    }

    fn load(w: &[u64]) -> [u64; W] {
        w[..W].try_into().expect("a state takes W words")
    }

    fn successors<K: GenSink<[u64; W]>>(s: &[u64; W], _inline: bool, sink: &mut K) -> u32 {
        let l = model::<W>();
        let words = l.facts.words;
        let mut n = 0u32;
        l.code.successors(&s[..words], &mut |chunk| match chunk {
            SuccessorChunk::Kept(states) => {
                n = n.saturating_add(u32::try_from(states.len() / words).unwrap_or(u32::MAX));
                if words == W {
                    for state in states.as_chunks::<W>().0 {
                        sink.generated();
                        sink.emit(state);
                    }
                } else {
                    for state in states.chunks_exact(words) {
                        sink.generated();
                        sink.emit(&pad(state));
                    }
                }
            }
            SuccessorChunk::Constrained => {
                n = n.saturating_add(1);
                l.gap.pruned();
                sink.generated();
            }
            SuccessorChunk::Overflow => {
                n = n.saturating_add(1);
                sink.generated();
                sink.overflow();
            }
            SuccessorChunk::Pruned(code) => {
                if !l.meta.pruned_checks {
                    fault(l, "a pruned successor's failure from a model that checks none");
                }
                if warpspec_abi::check_order::PrunedCheck::from_code(code).is_none() {
                    fault(l, format_args!("a pruned successor fails with the unknown code {code:#x}"));
                }
                // it accompanies a candidate already counted
                sink.pruned(code);
            }
        });
        n
    }

    #[inline]
    fn invariants_hold(s: &[u64; W]) -> u32 {
        // SAFETY: `s` holds a state of the model
        unsafe { (model::<W>().entry.invariants_hold)(s.as_ptr()) }
    }

    fn invariant_failures(s: &[u64; W], f: &mut dyn FnMut(u32)) {
        let l = model::<W>();
        let Some(failed) = l.entry.invariant_failed else {
            let code = Self::invariants_hold(s);
            if code != 0 {
                f(code);
            }
            return;
        };
        for k in 1..=l.meta.invariant_names.len() as u32 {
            // SAFETY: `s` holds a state of the model, and k names one of its invariants
            let code = unsafe { failed(s.as_ptr(), k) };
            if code != 0 {
                f(code);
            }
            // TLC stops on an invariant it fails to evaluate, so no later one is checked to
            // outrank that error
            if code & (INV_EVAL_ERROR | INV_OVERFLOW) != 0 {
                return;
            }
        }
    }

    fn fp128_support() -> Result<()> {
        ensure!(model::<W>().entry.fingerprint_hi.is_some(), "--fp128: the compiled model has no second fingerprint");
        Ok(())
    }

    #[inline]
    fn fingerprint(s: &[u64; W]) -> u64 {
        let l = model::<W>();
        // SAFETY: `s` holds a state of the model
        match unsafe { (l.entry.fingerprint)(s.as_ptr()) } {
            // 0 marks an empty slot, and mapping it to another key would merge two states
            0 => fault(l, "fingerprint returned 0, which marks an empty slot"),
            fp => fp,
        }
    }

    #[inline]
    fn fingerprint_hi(s: &[u64; W]) -> u64 {
        let l = model::<W>();
        // `fp128_support` refuses a run that would get here before it starts
        let hi = l.entry.fingerprint_hi.unwrap_or_else(|| fault(l, "the model has no second fingerprint"));
        // SAFETY: `s` holds a state of the model
        match unsafe { hi(s.as_ptr()) } {
            0 => fault(l, "fingerprint_hi returned 0, which marks an empty slot"),
            fp => fp,
        }
    }

    type Fp = u64;

    #[inline]
    fn fp(s: &[u64; W]) -> u64 {
        Self::fingerprint(s)
    }

    fn narrow<V: crate::generated::Narrow<Self>>(v: V) -> Option<V::Out> {
        Some(v.run())
    }

    const STANDARD_SLOT_HASH: bool = true;

    fn slot_of(fp: u64, cap: u64) -> u64 {
        ((fp >> 32) * cap) >> 32
    }

    fn live_state(s: &[u64; W], init: bool, out: &mut [u64]) -> u32 {
        let (l, f) = liveness::<W>();
        assert!(out.len() * 64 >= l.meta.live.state_atoms, "state atom buffer too short");
        // SAFETY: `s` holds a state of the model, and `out` every state atom's bit
        unsafe { (f.state)(s.as_ptr(), init, out.as_mut_ptr()) }
    }

    fn live_init(s: &[u64; W], out: &mut [u64]) -> Option<u32> {
        let (l, f) = liveness::<W>();
        assert!(out.len() * 64 >= l.meta.live.state_atoms, "state atom buffer too short");
        // SAFETY: as `live_state`'s
        f.init.map(|f| unsafe { f(s.as_ptr(), out.as_mut_ptr()) })
    }

    fn live_tableau(s: &[u64; W], out: &mut [u64]) -> u32 {
        let (l, f) = liveness::<W>();
        assert!(out.len() * 64 >= l.meta.live.state_atoms, "state atom buffer too short");
        // a model with no tableau atoms under a VIEW has none to test
        // SAFETY: as `live_state`'s
        f.tableau.map_or(0, |f| unsafe { f(s.as_ptr(), out.as_mut_ptr()) })
    }

    fn step_fault(s: &[u64; W], t: &[u64; W]) -> u32 {
        // SAFETY: `s` and `t` each hold a state of the model
        liveness::<W>().1.step_fault.map_or(0, |f| unsafe { f(s.as_ptr(), t.as_ptr()) })
    }

    fn atom_fault(s: &[u64; W], t: &[u64; W], k: u32) -> u32 {
        // SAFETY: `s` and `t` each hold a state of the model
        liveness::<W>().1.atom_fault.map_or(0, |f| unsafe { f(s.as_ptr(), t.as_ptr(), k) })
    }

    fn live_step(s: &[u64; W], t: &[u64; W], real: bool, out: &mut [u64]) -> u32 {
        let (l, f) = liveness::<W>();
        assert!(out.len() * 64 >= l.meta.live.step_atoms, "step atom buffer too short");
        // SAFETY: `s` and `t` each hold a state of the model, and `out` every step atom's bit
        unsafe { (f.step)(s.as_ptr(), t.as_ptr(), real, out.as_mut_ptr()) }
    }

    fn decode_var(s: &[u64; W], i: usize) -> Result<trace::Val> {
        let l = model::<W>();
        decoded(l, i, |out| l.code.decode_var(&s[..l.facts.words], i, out))
    }

    fn fmt_var(s: &[u64; W], i: usize, out: &mut String) -> Result<()> {
        Self::decode_var(s, i)?.write_tla(out);
        Ok(())
    }

    fn traced_successors(s: &[u64; W], f: &mut dyn FnMut(u32, &[u64; W])) {
        let l = model::<W>();
        let walked = l.code.traced_successors(&s[..l.facts.words], &mut |slot, t| {
            if slot as usize >= l.meta.slot_names.len() {
                fault(l, format_args!("a traced successor names slot {slot} of {}", l.meta.slot_names.len()));
            }
            f(slot, &pad(t));
        });
        answered(l, "traced_successors", walked);
    }

    fn ordered_builds(s: &[u64; W], visit: &mut dyn FnMut(OrderedBuild<'_, [u64; W]>) -> bool) -> OrderedWalk {
        walk_builds(s, visit)
    }

    fn lean_builds<F: FnMut(u32, u32, BuildOutcome, &[u64; W]) -> bool>(s: &[u64; W], visit: &mut F) -> OrderedWalk {
        walk_builds(s, |b| visit(b.slot, b.copies, b.outcome, b.state))
    }

    fn traced_pruned(s: &[u64; W], f: &mut dyn FnMut(u32, u32, &[u64])) {
        let l = model::<W>();
        let walked = l.code.traced_pruned(&s[..l.facts.words], &mut |slot, code, it| {
            if slot as usize >= l.meta.slot_names.len() {
                fault(l, format_args!("a pruned successor names slot {slot} of {}", l.meta.slot_names.len()));
            }
            f(slot, code, it);
        });
        answered(l, "traced_pruned", walked);
    }

    fn decode_pruned_var(s: &[u64; W], k: u32, it: &[u64], i: usize) -> Result<trace::Val> {
        let l = model::<W>();
        decoded(l, i, |out| l.code.decode_pruned_var(&s[..l.facts.words], k, it, i, out))
    }

    fn decode_init_pruned_var(j: usize, i: usize) -> Result<trace::Val> {
        let l = current();
        decoded(l, i, |out| l.code.decode_init_pruned_var(j, i, out))
    }

    fn fmt_pruned_var(s: &[u64; W], k: u32, it: &[u64], i: usize, out: &mut String) -> Result<()> {
        Self::decode_pruned_var(s, k, it, i)?.write_tla(out);
        Ok(())
    }

    fn fmt_init_pruned_var(j: usize, i: usize, out: &mut String) -> Result<()> {
        Self::decode_init_pruned_var(j, i)?.write_tla(out);
        Ok(())
    }

    fn decode_overflow_var(s: &[u64; W], _: trace::PrunedChecks, i: usize) -> Result<trace::Val> {
        let l = model::<W>();
        decoded(l, i, |out| l.code.decode_failed_var(&s[..l.facts.words], i, out))
    }

    fn next_overflow_action(s: &[u64; W], _: trace::PrunedChecks) -> NextOverflow {
        let l = model::<W>();
        let found = answered(l, "first_next_failure", l.code.first_next_failure(&s[..l.facts.words]));
        if let NextOverflow::Action(failed) = &found {
            named(l, failed);
        }
        found
    }

    fn overflow_action(s: &[u64; W], checks: trace::PrunedChecks) -> Option<OverflowAction> {
        /// Whether a state's successors include an overflow event, or, in a run that checks
        /// pruned states, a pruned successor whose sequence its slot cut short, which leaves
        /// the encoding too
        struct Seen {
            failed: bool,
            truncated: bool,
        }
        impl<St> GenSink<St> for Seen {
            fn generated(&mut self) {}
            fn emit(&mut self, _: &St) {}
            fn overflow(&mut self) {
                self.failed = true;
            }
            fn pruned(&mut self, code: u32) {
                self.failed |= self.truncated && code == PRUNED_TRUNCATED;
            }
        }
        // the trace walks compile on demand, so a state the search's own code expands without a
        // failure never asks for them
        let truncated = checks == trace::PrunedChecks::Checked;
        let mut seen = Seen { failed: false, truncated };
        Self::successors(s, false, &mut seen);
        if !seen.failed {
            return None;
        }
        let l = model::<W>();
        let failed = answered(l, "first_failure", l.code.first_failure(&s[..l.facts.words], truncated));
        named(l, &failed);
        Some(failed)
    }
}

/// The installed model and its liveness functions
fn liveness<const W: usize>() -> (&'static Loaded, LiveEntry) {
    let l = model::<W>();
    (l, l.entry.liveness.expect("the liveness pass runs only on a model with liveness tables"))
}

/// Stops the run on a failed build of a slot the model does not have
fn named(l: &Loaded, failed: &OverflowAction) {
    match failed {
        OverflowAction::Slot { slot, .. } if *slot as usize >= l.meta.slot_names.len() => {
            fault(l, format_args!("a failed build names slot {slot} of {}", l.meta.slot_names.len()));
        }
        OverflowAction::Slot { .. } | OverflowAction::Unnamed => {}
    }
}

/// Runs `$body` with `$p` bound to `DynamicSpec` at width `$w`, one of `WIDTHS`; the arms list
/// `WIDTHS`
macro_rules! with_width {
    ($w:expr, $p:ident, $body:expr) => {
        match $w {
            1 => { type $p = $crate::compiled::DynamicSpec<1>; $body }
            2 => { type $p = $crate::compiled::DynamicSpec<2>; $body }
            3 => { type $p = $crate::compiled::DynamicSpec<3>; $body }
            4 => { type $p = $crate::compiled::DynamicSpec<4>; $body }
            5 => { type $p = $crate::compiled::DynamicSpec<5>; $body }
            6 => { type $p = $crate::compiled::DynamicSpec<6>; $body }
            7 => { type $p = $crate::compiled::DynamicSpec<7>; $body }
            8 => { type $p = $crate::compiled::DynamicSpec<8>; $body }
            9 => { type $p = $crate::compiled::DynamicSpec<9>; $body }
            10 => { type $p = $crate::compiled::DynamicSpec<10>; $body }
            11 => { type $p = $crate::compiled::DynamicSpec<11>; $body }
            12 => { type $p = $crate::compiled::DynamicSpec<12>; $body }
            13 => { type $p = $crate::compiled::DynamicSpec<13>; $body }
            14 => { type $p = $crate::compiled::DynamicSpec<14>; $body }
            15 => { type $p = $crate::compiled::DynamicSpec<15>; $body }
            16 => { type $p = $crate::compiled::DynamicSpec<16>; $body }
            20 => { type $p = $crate::compiled::DynamicSpec<20>; $body }
            24 => { type $p = $crate::compiled::DynamicSpec<24>; $body }
            32 => { type $p = $crate::compiled::DynamicSpec<32>; $body }
            48 => { type $p = $crate::compiled::DynamicSpec<48>; $body }
            64 => { type $p = $crate::compiled::DynamicSpec<64>; $body }
            80 => { type $p = $crate::compiled::DynamicSpec<80>; $body }
            96 => { type $p = $crate::compiled::DynamicSpec<96>; $body }
            128 => { type $p = $crate::compiled::DynamicSpec<128>; $body }
            192 => { type $p = $crate::compiled::DynamicSpec<192>; $body }
            256 => { type $p = $crate::compiled::DynamicSpec<256>; $body }
            384 => { type $p = $crate::compiled::DynamicSpec<384>; $body }
            512 => { type $p = $crate::compiled::DynamicSpec<512>; $body }
            w => unreachable!("no driver for width {w}; WIDTHS and with_width! disagree"),
        }
    };
}
pub(crate) use with_width;

/// [`with_width!`] at the powers of two alone, for a run keyed on 128 bits
#[cfg(feature = "dynamic")]
macro_rules! with_wide_width {
    ($w:expr, $p:ident, $body:expr) => {
        match $w {
            1 => { type $p = $crate::compiled::DynamicSpec<1>; $body }
            2 => { type $p = $crate::compiled::DynamicSpec<2>; $body }
            4 => { type $p = $crate::compiled::DynamicSpec<4>; $body }
            8 => { type $p = $crate::compiled::DynamicSpec<8>; $body }
            16 => { type $p = $crate::compiled::DynamicSpec<16>; $body }
            32 => { type $p = $crate::compiled::DynamicSpec<32>; $body }
            64 => { type $p = $crate::compiled::DynamicSpec<64>; $body }
            128 => { type $p = $crate::compiled::DynamicSpec<128>; $body }
            256 => { type $p = $crate::compiled::DynamicSpec<256>; $body }
            512 => { type $p = $crate::compiled::DynamicSpec<512>; $body }
            w => unreachable!("no --fp128 driver for width {w}"),
        }
    };
}
#[cfg(feature = "dynamic")]
pub(crate) use with_wide_width;

#[cfg(test)]
mod tests {
    use std::panic::{AssertUnwindSafe, catch_unwind};

    use super::*;
    use crate::generated::{BuildOutcome, WithModel};

    /// A model whose `successors` delivers `events` from every state and whose ordered walk
    /// reports one build of `slot`, `copies` times
    struct Scripted {
        events: Vec<SuccessorChunk<'static>>,
        slot: u32,
        copies: u32,
    }

    unsafe extern "C" fn holds(_: *const u64) -> u32 {
        0
    }

    unsafe extern "C" fn first_word(s: *const u64) -> u64 {
        // SAFETY: the host passes a state of at least one word
        unsafe { *s + 1 }
    }

    // SAFETY: the entry functions read the first word of a state at most
    unsafe impl CompiledCode for Scripted {
        fn entry(&self) -> Entry {
            Entry { invariants_hold: holds, invariant_failed: None, fingerprint: first_word, fingerprint_hi: None, liveness: None }
        }

        fn successors(&self, _: &[u64], deliver: &mut dyn FnMut(SuccessorChunk<'_>)) {
            self.events.iter().for_each(|&event| deliver(event));
        }

        fn traced_successors(&self, _: &[u64], _: &mut dyn FnMut(u32, &[u64])) -> Result<()> {
            Err(eyre!("no walk"))
        }

        fn ordered_builds(&self, s: &[u64], visit: &mut dyn FnMut(OrderedBuild<'_, [u64]>) -> bool) -> OrderedWalk {
            visit(OrderedBuild { slot: self.slot, copies: self.copies, cursor: &[], outcome: BuildOutcome::Kept, state: s });
            OrderedWalk::Walked(self.copies)
        }

        fn traced_pruned(&self, _: &[u64], _: &mut dyn FnMut(u32, u32, &[u64])) -> Result<()> {
            Ok(())
        }

        fn first_failure(&self, _: &[u64], _: bool) -> Result<OverflowAction> {
            Err(eyre!("no walk"))
        }

        fn first_next_failure(&self, _: &[u64]) -> Result<NextOverflow> {
            Ok(NextOverflow::None)
        }

        fn decode_var(&self, s: &[u64], var: usize, out: &mut ValueWriter) -> Result<()> {
            out.open(trace::Kind::Rec);
            out.field("word");
            out.int(s[var] as i64);
            out.close();
            Ok(())
        }

        fn decode_pruned_var(&self, _: &[u64], _: u32, _: &[u64], _: usize, _: &mut ValueWriter) -> Result<()> {
            Ok(())
        }

        fn decode_init_pruned_var(&self, _: usize, _: usize, _: &mut ValueWriter) -> Result<()> {
            Ok(())
        }

        fn decode_failed_var(&self, _: &[u64], _: usize, _: &mut ValueWriter) -> Result<()> {
            Ok(())
        }

        fn arena(&self) -> Option<&dyn ModelArena> {
            None
        }

        fn start_runtime(&self) {
            crate::rt::reg_set(true, 0, 1, 42);
        }
    }

    /// A 17-word model, which runs padded at 20 words, with one slot and two initial states
    fn facts() -> ModelFacts {
        ModelFacts {
            name: "scripted".into(),
            words: 17,
            check_deadlock: true,
            symmetry: false,
            view: false,
            init: (0..34).collect(),
            init_generated: 2,
            init_order: InitOrder::Placed(Vec::new()),
            init_stop: None,
            unkeyed_init: Vec::new(),
            var_names: vec!["x".into()],
            slot_names: vec!["Next".into()],
            actions: Some(vec![0]),
            traces_copies: true,
            invariant_names: Vec::new(),
            inv_one_code: false,
            dense_key_bits: 0,
            pruned: PrunedFacts::NotNeeded,
            runtime: None,
            liveness: None,
        }
    }

    fn scripted(events: Vec<SuccessorChunk<'static>>) -> Arc<Scripted> {
        Arc::new(Scripted { events, slot: 0, copies: 1 })
    }

    fn alone<T, F: WithModel<Out = Result<T>>>(facts: ModelFacts, code: Arc<dyn CompiledCode>, run: F) -> Result<T> {
        run_alone(installed(Arc::new(facts), code), Properties::Checked, run)?
    }

    /// What a successor sink was told, in order
    #[derive(Debug, PartialEq, Eq)]
    enum Told {
        Generated,
        Emit(Vec<u64>),
        Overflow,
        Pruned(u32),
    }

    #[derive(Default)]
    struct Recorder(Vec<Told>);

    impl<St: AsRef<[u64]>> GenSink<St> for Recorder {
        fn generated(&mut self) {
            self.0.push(Told::Generated);
        }
        fn emit(&mut self, s: &St) {
            self.0.push(Told::Emit(s.as_ref().to_vec()));
        }
        fn overflow(&mut self) {
            self.0.push(Told::Overflow);
        }
        fn pruned(&mut self, code: u32) {
            self.0.push(Told::Pruned(code));
        }
    }

    /// Runs the successors of the model's first initial state
    struct Expand;

    impl WithModel for Expand {
        type Out = Result<(u32, Vec<Told>)>;
        fn run<P: Spec>(self) -> Self::Out {
            let mut sink = Recorder::default();
            let n = P::successors(&P::init()[0], false, &mut sink);
            Ok((n, sink.0))
        }
    }

    /// How the ordered walk of the model's first initial state ended, and its builds
    struct Walk;

    impl WithModel for Walk {
        type Out = Result<(OrderedWalk, usize)>;
        fn run<P: Spec>(self) -> Self::Out {
            let mut builds = 0;
            let end = P::ordered_builds(&P::init()[0], &mut |_| {
                builds += 1;
                false
            });
            Ok((end, builds))
        }
    }

    fn panicked<T>(f: impl FnOnce() -> T) -> String {
        match catch_unwind(AssertUnwindSafe(f)) {
            Ok(_) => panic!("the run did not stop"),
            Err(p) => p.downcast_ref::<String>().cloned().unwrap_or_default(),
        }
    }

    #[test]
    fn every_width_has_a_driver() {
        assert!(WIDTHS.windows(2).all(|p| p[0] < p[1]), "{WIDTHS:?}");
        assert_eq!(WIDTHS.last(), Some(&MAX_WORDS));
        for &w in WIDTHS {
            assert_eq!(with_width!(w, D, D::W), w);
            assert_eq!(Width::of(w).unwrap().driver(), w);
        }
        // past 16 words the padding stays within a third of the driver's states
        for p in WIDTHS.windows(2).filter(|p| p[0] >= 16) {
            assert!(3 * (p[1] - p[0] - 1) <= p[1], "{} to {}", p[0], p[1]);
        }
        for words in [0, MAX_WORDS + 1, usize::MAX] {
            assert_eq!(Width::of(words), Err(WidthRefusal { words }));
        }
        let width = Width::of(65).unwrap();
        assert_eq!((width.words(), width.driver()), (65, 80));
    }

    #[test]
    fn events_reach_the_sink_in_order_padded_to_the_driver_width() {
        let _runtime = crate::rt::test_support::runtime_alone();
        const KEPT: [u64; 34] = {
            let mut s = [7; 34];
            s[17] = 8;
            s
        };
        let code = scripted(vec![SuccessorChunk::Kept(&KEPT), SuccessorChunk::Constrained, SuccessorChunk::Pruned(1), SuccessorChunk::Overflow]);
        let checked = ModelFacts { pruned: PrunedFacts::Checked { init_codes: Vec::new() }, ..facts() };
        let (n, told) = alone(checked, code, Expand).unwrap();
        let state = |first: u64| {
            let mut s = vec![7; 17];
            s[0] = first;
            s.resize(20, 0);
            s
        };
        assert_eq!(n, 4);
        assert_eq!(
            told,
            [
                Told::Generated,
                Told::Emit(state(7)),
                Told::Generated,
                Told::Emit(state(8)),
                Told::Generated,
                Told::Pruned(1),
                Told::Generated,
                Told::Overflow
            ]
        );
    }

    /// The model goes with its padded initial states, which the run borrows to its end
    #[test]
    fn a_session_frees_its_model_however_it_ends() {
        /// Reads the initial states again after the first list was handed out, then ends as told
        struct Ends(fn() -> Result<()>);

        impl WithModel for Ends {
            type Out = Result<u64>;
            fn run<P: Spec>(self) -> Self::Out {
                let (first, again) = (P::init(), P::init());
                assert!(std::ptr::eq(first, again), "one list for each width");
                let sum = first.iter().flat_map(|s| s.as_ref()).sum();
                (self.0)()?;
                Ok(sum)
            }
        }

        let _runtime = crate::rt::test_support::runtime_alone();
        let run = |end: fn() -> Result<()>| {
            let code = scripted(Vec::new());
            let held = Arc::downgrade(&code);
            let out = catch_unwind(AssertUnwindSafe(|| alone(facts(), code, Ends(end))));
            assert!(CURRENT.load(Ordering::Acquire).is_null(), "the model is still installed");
            assert_eq!(held.strong_count(), 0, "the model outlived its session");
            out
        };
        assert_eq!(run(|| Ok(())).expect("no panic").expect("an answer"), (0..34).sum::<u64>());
        assert_eq!(run(|| Err(eyre!("stopped"))).expect("no panic").unwrap_err().to_string(), "stopped");
        assert!(run(|| panic!("broke")).is_err());
    }

    #[test]
    fn an_unknown_pruned_code_stops_the_run() {
        let _runtime = crate::rt::test_support::runtime_alone();
        for code in [0, INV_EVAL_ERROR, warpspec_abi::PRUNED_PROPERTY, 1 << 31 | 1] {
            let checked = ModelFacts { pruned: PrunedFacts::Checked { init_codes: Vec::new() }, ..facts() };
            let why = panicked(|| alone(checked, scripted(vec![SuccessorChunk::Pruned(code)]), Expand));
            assert_eq!(why, format!("compiled model scripted: a pruned successor fails with the unknown code {code:#x}"));
        }
    }

    #[test]
    fn a_build_no_walk_makes_is_malformed() {
        let _runtime = crate::rt::test_support::runtime_alone();
        for (slot, copies, end) in [(0, 2, OrderedWalk::Walked(2)), (1, 1, OrderedWalk::Malformed), (0, 0, OrderedWalk::Malformed)] {
            let code = Arc::new(Scripted { events: Vec::new(), slot, copies });
            let walked = alone(facts(), code, Walk).unwrap();
            assert_eq!(walked, (end, usize::from(end != OrderedWalk::Malformed)), "slot {slot}, {copies} copies");
        }
    }

    #[test]
    fn a_decoded_value_is_the_one_written() {
        let _runtime = crate::rt::test_support::runtime_alone();
        struct Decode;
        impl WithModel for Decode {
            type Out = Result<trace::Val>;
            fn run<P: Spec>(self) -> Self::Out {
                P::decode_var(&P::init()[1], 0)
            }
        }
        let val = alone(facts(), scripted(Vec::new()), Decode).unwrap();
        assert_eq!(val, trace::Val::Rec(vec![("word", trace::Val::Int(17))]));
    }

    #[test]
    fn a_runtime_model_starts_its_own_runtime_and_leaves_nothing_behind() {
        /// The registers once the model's start ran, and the slots' last recovery effects
        struct Start;
        impl WithModel for Start {
            type Out = Result<(Vec<(i64, i64)>, Vec<u32>)>;
            fn run<P: Spec>(self) -> Self::Out {
                let rt = P::meta().runtime.expect("a model with a runtime");
                assert_eq!((rt.one_worker, rt.prints), (true, false));
                (rt.start)();
                Ok((crate::rt::snapshot().into_iter().collect(), rt.recovery.expect("recovery effects").through.to_vec()))
            }
        }
        let _runtime = crate::rt::test_support::runtime_alone();
        let with = |through: Vec<u32>| {
            let recovery = Some(RecoveryFacts { seeds: 1, init_reads: false, through });
            ModelFacts { runtime: Some(ModelRuntime { one_worker: true, prints: false, recovery }), ..facts() }
        };
        let started = alone(with(vec![3]), scripted(Vec::new()), Start).unwrap();
        assert_eq!(started, (vec![(1, 42)], vec![3]));
        assert!(crate::rt::snapshot().is_empty());
        let why = alone(with(vec![3, 4]), scripted(Vec::new()), Start).unwrap_err();
        assert_eq!(why.to_string(), "recovery effects need one TLC action per slot");
    }

    fn liveness() -> LivenessFacts {
        LivenessFacts {
            state_atoms: 1,
            step_atoms: 1,
            atom_names: vec!["P".into(), "A".into()],
            fairness: vec![Fairness { strong: false, enabled_atom: 0, step_atom: 0 }],
            init: Vec::new(),
            action: Vec::new(),
            checks: vec![LivenessCheck {
                property: "Live".into(),
                nodes: vec![TableauNode { initial: true, literals: vec![1], successors: vec![0] }],
                accepting: vec![vec![0]],
            }],
            solutions: vec![Solution { action: vec![1], state: vec![0], init_nodes: 1, nodes: vec![vec![1]] }],
            tableau_atoms: Some(vec![0]),
            safety_sinks: Vec::new(),
        }
    }

    #[test]
    fn liveness_tables_index_only_what_they_hold() {
        parse_live(&liveness()).unwrap();
        let refused = |change: fn(&mut LivenessFacts), why: &str| {
            let mut t = liveness();
            change(&mut t);
            assert_eq!(parse_live(&t).err().map(|e| e.to_string()).as_deref(), Some(why));
        };
        refused(|t| t.atom_names.truncate(1), "1 labels for 2 atoms");
        refused(|t| t.fairness[0].step_atom = 1, "fairness names step atom 1 of 1");
        refused(|t| t.init = vec![PropertyAtom { property: "I".into(), atom: 3 }], "init names state atom 3 of 1");
        refused(|t| t.checks[0].nodes[0].literals = vec![1 << 2], "checks[0] names state atom 1 of 1");
        refused(|t| t.checks[0].nodes[0].successors = vec![1], "checks[0]: a node leads to a node past its 1");
        refused(|t| t.checks[0].accepting = vec![vec![1]], "checks[0]: an acceptance set names a node past its 1");
        refused(|t| t.solutions[0].init_nodes = 2, "solutions[0]: 2 initial nodes past 1 total nodes");
        refused(|t| t.safety_sinks = vec![u32::MAX, 0], "2 safety sinks for 1 checks");
        refused(|t| t.safety_sinks = vec![0], "safety_sinks[0] node 0 is not a literal-free self-loop");
    }

    #[test]
    fn liveness_tables_without_their_code_are_refused() {
        let _runtime = crate::rt::test_support::runtime_alone();
        let facts = ModelFacts { liveness: Some(liveness()), ..facts() };
        let why = alone(facts, scripted(Vec::new()), Expand).unwrap_err();
        assert_eq!(why.to_string(), "the liveness tables and the liveness atoms' code disagree");
    }
}

/// A compiled-in model behind [`CompiledCode`] answers every request as it does compiled in
#[cfg(test)]
mod parity {
    use std::num::{NonZeroU32, NonZeroU64, NonZeroUsize};

    use serde_json::Value;
    use warpspec_abi::wire::claim::{BfsExit, EngineStop, Request, Search, SearchExit, Stop, ViewTurns, WalkRequest};

    use super::*;
    use crate::generated::{self, ClaimSearch};
    use crate::search::test_support::{claim, div, family, pruned, request};
    use crate::{HostExit, Storage, StorageTable};

    /// The compiled-in model `P` seen as code compiled in the process
    struct Mirror<P> {
        entry: Entry,
        arena: Option<Arena>,
        /// What Init printed and set, for a mirror given a runtime
        start: fn(),
        model: std::marker::PhantomData<fn() -> P>,
    }

    /// An arena whose model left the operation it names unanswered, if any
    struct Arena(Option<ArenaUnanswered>);

    impl ModelArena for Arena {
        fn export(&self) -> std::result::Result<Vec<u8>, ArenaUnanswered> {
            Ok(Vec::new())
        }

        fn install(&self, _: &[u8]) -> std::result::Result<(), String> {
            Ok(())
        }

        fn unanswered(&self) -> Option<ArenaUnanswered> {
            self.0.clone()
        }
    }

    /// Delivers what a generated model tells its sink
    struct Deliver<'a> {
        to: &'a mut dyn FnMut(SuccessorChunk<'_>),
        /// A candidate counted whose end is not known yet
        pending: bool,
    }

    impl Deliver<'_> {
        /// A candidate nothing followed was constrained away
        fn settle(&mut self) {
            if std::mem::take(&mut self.pending) {
                (self.to)(SuccessorChunk::Constrained);
            }
        }
    }

    impl<St: AsRef<[u64]>> GenSink<St> for Deliver<'_> {
        fn generated(&mut self) {
            self.settle();
            self.pending = true;
        }

        fn emit(&mut self, s: &St) {
            self.pending = false;
            (self.to)(SuccessorChunk::Kept(s.as_ref()));
        }

        fn overflow(&mut self) {
            self.pending = false;
            (self.to)(SuccessorChunk::Overflow);
        }

        fn pruned(&mut self, code: u32) {
            self.settle();
            (self.to)(SuccessorChunk::Pruned(code));
        }
    }

    fn write(v: &trace::Val, out: &mut ValueWriter) {
        match v {
            trace::Val::Int(i) => out.int(*i),
            trace::Val::Bool(b) => out.boolean(*b),
            trace::Val::Str(s) => out.string(s),
            trace::Val::Model(s) => out.model_value(s),
            trace::Val::Set(xs) | trace::Val::Seq(xs) => {
                out.open(if matches!(v, trace::Val::Set(_)) { trace::Kind::Set } else { trace::Kind::Seq });
                xs.iter().for_each(|x| write(x, out));
                out.close();
            }
            trace::Val::Rec(fields) => {
                out.open(trace::Kind::Rec);
                for (name, x) in fields {
                    out.field(name);
                    write(x, out);
                }
                out.close();
            }
            trace::Val::Fun(pairs) => {
                out.open(trace::Kind::Fun);
                for (k, x) in pairs {
                    write(k, out);
                    write(x, out);
                }
                out.close();
            }
        }
    }

    /// The state at `s`, for an entry point of `P`
    fn state<P: Spec>(s: *const u64) -> P::St {
        // SAFETY: the host passes a readable state of the model's words
        P::load(unsafe { std::slice::from_raw_parts(s, P::words()) })
    }

    /// The words at `out` that hold `atoms` atoms
    fn atoms<'a>(out: *mut u64, atoms: usize) -> &'a mut [u64] {
        // SAFETY: the host passes an `out` of a word per 64 atoms
        unsafe { std::slice::from_raw_parts_mut(out, atoms.div_ceil(64).max(1)) }
    }

    unsafe extern "C" fn invariants_hold<P: Spec>(s: *const u64) -> u32 {
        P::invariants_hold(&state::<P>(s))
    }

    unsafe extern "C" fn invariant_failed<P: Spec>(s: *const u64, k: u32) -> u32 {
        let mut code = 0;
        P::invariant_failures(&state::<P>(s), &mut |c| {
            if warpspec_abi::decode_inv_code(c).is_some_and(|d| d.index + 1 == k as usize) {
                code = c;
            }
        });
        code
    }

    unsafe extern "C" fn fingerprint<P: Spec>(s: *const u64) -> u64 {
        P::fingerprint(&state::<P>(s))
    }

    unsafe extern "C" fn fingerprint_hi<P: Spec>(s: *const u64) -> u64 {
        P::fingerprint_hi(&state::<P>(s))
    }

    unsafe extern "C" fn live_state<P: Spec>(s: *const u64, init: bool, out: *mut u64) -> u32 {
        P::live_state(&state::<P>(s), init, atoms(out, P::meta().live.state_atoms))
    }

    unsafe extern "C" fn live_step<P: Spec>(s: *const u64, t: *const u64, real: bool, out: *mut u64) -> u32 {
        P::live_step(&state::<P>(s), &state::<P>(t), real, atoms(out, P::meta().live.step_atoms))
    }

    unsafe extern "C" fn live_init<P: Spec>(s: *const u64, out: *mut u64) -> u32 {
        P::live_init(&state::<P>(s), atoms(out, P::meta().live.state_atoms)).expect("a generated model tests its initial predicates alone")
    }

    unsafe extern "C" fn live_tableau<P: Spec>(s: *const u64, out: *mut u64) -> u32 {
        P::live_tableau(&state::<P>(s), atoms(out, P::meta().live.state_atoms))
    }

    unsafe extern "C" fn step_fault<P: Spec>(s: *const u64, t: *const u64) -> u32 {
        P::step_fault(&state::<P>(s), &state::<P>(t))
    }

    unsafe extern "C" fn atom_fault<P: Spec>(s: *const u64, t: *const u64, k: u32) -> u32 {
        P::atom_fault(&state::<P>(s), &state::<P>(t), k)
    }

    // SAFETY: each entry function reads one state and writes its atoms' words
    unsafe impl<P: Spec> CompiledCode for Mirror<P> {
        fn entry(&self) -> Entry {
            self.entry
        }

        fn successors(&self, s: &[u64], deliver: &mut dyn FnMut(SuccessorChunk<'_>)) {
            let mut sink = Deliver { to: deliver, pending: false };
            P::successors(&P::load(s), false, &mut sink);
            sink.settle();
        }

        fn traced_successors(&self, s: &[u64], visit: &mut dyn FnMut(u32, &[u64])) -> Result<()> {
            P::traced_successors(&P::load(s), &mut |slot, t| visit(slot, t.as_ref()));
            Ok(())
        }

        fn ordered_builds(&self, s: &[u64], visit: &mut dyn FnMut(OrderedBuild<'_, [u64]>) -> bool) -> OrderedWalk {
            P::ordered_builds(&P::load(s), &mut |b| visit(OrderedBuild { slot: b.slot, copies: b.copies, cursor: b.cursor, outcome: b.outcome, state: b.state.as_ref() }))
        }

        fn traced_pruned(&self, s: &[u64], visit: &mut dyn FnMut(u32, u32, &[u64])) -> Result<()> {
            P::traced_pruned(&P::load(s), visit);
            Ok(())
        }

        fn first_failure(&self, s: &[u64], truncated: bool) -> Result<OverflowAction> {
            let checks = if truncated { trace::PrunedChecks::Checked } else { trace::PrunedChecks::Unchecked };
            P::overflow_action(&P::load(s), checks).ok_or_else(|| eyre!("no build of the state fails"))
        }

        fn first_next_failure(&self, s: &[u64]) -> Result<NextOverflow> {
            Ok(P::next_overflow_action(&P::load(s), trace::PrunedChecks::Checked))
        }

        fn decode_var(&self, s: &[u64], var: usize, out: &mut ValueWriter) -> Result<()> {
            write(&P::decode_var(&P::load(s), var)?, out);
            Ok(())
        }

        fn decode_pruned_var(&self, s: &[u64], slot: u32, it: &[u64], var: usize, out: &mut ValueWriter) -> Result<()> {
            write(&P::decode_pruned_var(&P::load(s), slot, it, var)?, out);
            Ok(())
        }

        fn decode_init_pruned_var(&self, j: usize, var: usize, out: &mut ValueWriter) -> Result<()> {
            write(&P::decode_init_pruned_var(j, var)?, out);
            Ok(())
        }

        fn decode_failed_var(&self, s: &[u64], var: usize, out: &mut ValueWriter) -> Result<()> {
            write(&P::decode_overflow_var(&P::load(s), trace::PrunedChecks::Checked, var)?, out);
            Ok(())
        }

        fn arena(&self) -> Option<&dyn ModelArena> {
            self.arena.as_ref().map(|a| a as &dyn ModelArena)
        }

        fn start_runtime(&self) {
            (self.start)()
        }
    }

    fn owned(names: &[&str]) -> Vec<String> {
        names.iter().map(|&n| n.to_owned()).collect()
    }

    fn facts<P: Spec>() -> ModelFacts {
        let m = P::meta();
        assert!(m.runtime.is_none() && m.intern.is_none(), "{}: a mirror carries neither", m.name);
        let live = &m.live;
        let props = |ps: &[(&str, u32)]| ps.iter().map(|&(property, atom)| PropertyAtom { property: property.to_owned(), atom }).collect();
        ModelFacts {
            name: m.name.to_owned(),
            words: P::words(),
            check_deadlock: m.check_deadlock,
            symmetry: m.symmetry,
            view: m.view,
            init: P::init().iter().flat_map(|s| s.as_ref().iter().copied()).collect(),
            init_generated: m.init_generated,
            init_order: match m.init_replay {
                InitReplay::Indexed(at) => InitOrder::Placed(at.to_vec()),
                InitReplay::AllBeforeFirstCheck => InitOrder::EffectsFirst,
            },
            init_stop: m.init_error,
            unkeyed_init: P::unkeyed_init(),
            var_names: owned(m.var_names),
            slot_names: owned(m.slot_names),
            actions: Some(m.tlc_action_ids.to_vec()),
            traces_copies: m.labels_each_copy,
            invariant_names: owned(m.invariant_names),
            inv_one_code: m.inv_one_code,
            dense_key_bits: m.dense_key_bits,
            pruned: if m.pruned_checks { PrunedFacts::Checked { init_codes: m.init_pruned.to_vec() } } else { PrunedFacts::NotNeeded },
            runtime: None,
            liveness: live.on.then(|| LivenessFacts {
                state_atoms: live.state_atoms as u32,
                step_atoms: live.step_atoms as u32,
                atom_names: owned(live.atom_names),
                fairness: live.fair.iter().map(|&(strong, enabled_atom, step_atom)| Fairness { strong, enabled_atom, step_atom }).collect(),
                init: props(live.init),
                action: props(live.action),
                checks: live
                    .checks
                    .iter()
                    .map(|&(property, nodes, accepting)| LivenessCheck {
                        property: property.to_owned(),
                        nodes: nodes.iter().map(|&(initial, literals, successors)| TableauNode { initial, literals: literals.to_vec(), successors: successors.to_vec() }).collect(),
                        accepting: accepting.iter().map(|a| a.to_vec()).collect(),
                    })
                    .collect(),
                solutions: live
                    .solutions
                    .iter()
                    .map(|&(action, state, init_nodes, nodes)| Solution { action: action.to_vec(), state: state.to_vec(), init_nodes, nodes: nodes.iter().map(|n| n.to_vec()).collect() })
                    .collect(),
                tableau_atoms: live.tableau.map(<[u32]>::to_vec),
                safety_sinks: live.safety_sinks.to_vec(),
            }),
        }
    }

    impl<P: Spec> Mirror<P> {
        fn new() -> Self {
            let liveness = P::meta().live.on.then_some(LiveEntry {
                state: live_state::<P>,
                step: live_step::<P>,
                init: Some(live_init::<P>),
                tableau: Some(live_tableau::<P>),
                step_fault: Some(step_fault::<P>),
                atom_fault: Some(atom_fault::<P>),
            });
            let entry = Entry {
                invariants_hold: invariants_hold::<P>,
                invariant_failed: Some(invariant_failed::<P>),
                fingerprint: fingerprint::<P>,
                fingerprint_hi: Some(fingerprint_hi::<P>),
                liveness,
            };
            Self { entry, arena: None, start: || unreachable!("the mirror has no runtime"), model: std::marker::PhantomData }
        }

        fn live_entry(&mut self) -> &mut LiveEntry {
            self.entry.liveness.as_mut().expect("a model with liveness tables")
        }
    }

    /// Breadth first over `P`'s mirror, with `edit` made to it
    fn search<P: Spec>(storage: &Storage, edit: impl FnOnce(&mut ModelFacts, &mut Mirror<P>)) -> Result<HostExit> {
        let (mut facts, mut code) = (facts::<P>(), Mirror::<P>::new());
        edit(&mut facts, &mut code);
        claim_alone(Arc::new(facts), Arc::new(code), &request::<P>(Search::Bfs), storage)
    }

    /// An exit's message, without the time and memory its temporal checks took, how its workers
    /// shared the batches, and the index, which only a compiled-in model describes its keys for
    fn message(exit: Result<HostExit>) -> Value {
        let bytes = exit.unwrap_or_else(|e| panic!("{e:#}")).encode().unwrap();
        let mut message: Value = serde_json::from_slice(&bytes).unwrap();
        message["index"].take();
        let mut claim: Value = serde_json::from_str(message["claim"].as_str().unwrap()).unwrap();
        if let Some(dispatch) = claim.get_mut("dispatch") {
            dispatch.take();
        }
        message["claim"] = claim;
        if let Some(stats) = message["liveness"].as_object_mut() {
            stats.retain(|name, _| name != "check_s" && name != "array_bytes");
        }
        message
    }

    /// Why a search gave no answer
    fn refusal(exit: Result<HostExit>) -> String {
        match exit {
            Ok(exit) => match exit.claim().outcome() {
                SearchExit::Stopped(EngineStop { reason: Stop::Refusal { reason, .. } | Stop::Internal { message: reason }, .. }) => reason.as_str().to_owned(),
                answer => panic!("{answer:?}"),
            },
            Err(e) => match e.downcast::<crate::HostStop>() {
                Ok(stop) => stop.message,
                Err(e) => panic!("{e:#}"),
            },
        }
    }

    /// The stem's and the cycle's states of the lasso a search found
    fn lasso(exit: &HostExit) -> (u64, u64) {
        let lasso = match exit.claim().outcome() {
            SearchExit::Bfs(BfsExit::Lasso(found)) => &found.lasso,
            SearchExit::Bfs(BfsExit::LassoStop(found)) => &found.lasso,
            answer => panic!("{answer:?}"),
        };
        (lasso.close_to, lasso.nodes.len() as u64 - lasso.close_to)
    }

    /// [`run_alone`] at a width wider than the model needs
    fn run_in<T, F: WithModel<Out = Result<T>>>(width: Width, facts: Arc<ModelFacts>, code: Arc<dyn CompiledCode>, run: F) -> Result<T> {
        session(installed(facts, code), Properties::Checked, |_| Ok(with_width!(width.driver, P, run.run::<P>())))?
    }

    /// `P` and its mirror send the same message: breadth first under each table, depth limited
    /// and on seeded walks, and, where `padded`, on drivers wider than its states
    fn same<P: Spec>(padded: bool) {
        same_searches::<P>(padded);
        let walks = WalkRequest {
            seed: 11,
            depth: NonZeroU64::new(20).unwrap(),
            workers: NonZeroU32::MIN,
            requested: NonZeroU64::new(200).unwrap(),
            selected_walk: None,
            actions: P::meta().tlc_action_ids.iter().max().map_or(0, |last| last + 1),
        };
        agree::<P>(Search::Simulate(walks), StorageTable::Exact, padded);
    }

    /// As [`same`], without the walks: an old generated model counts the passing successors its
    /// constraint prunes without naming them, and a walk needs each one's action
    fn same_searches<P: Spec>(padded: bool) {
        for table in [StorageTable::Exact, StorageTable::Compact((1u64 << 14).try_into().unwrap()), StorageTable::Wide] {
            agree::<P>(Search::Bfs, table, padded);
        }
        // a depth-limited search checks no temporal property
        if !P::meta().live.checks_temporal() {
            let limited = Search::Dfid { bound: NonZeroU64::new(6).unwrap(), max_set_size: NonZeroU64::new(1_000_000).unwrap() };
            agree::<P>(limited, StorageTable::Exact, padded);
        }
    }

    fn agree<P: Spec>(search: Search, table: StorageTable, padded: bool) {
        let name = P::meta().name;
        let request: Request = request::<P>(search);
        let storage = Storage { workers: NonZeroUsize::new(4), table, ..Default::default() };
        let want = message(claim::<P>(&request, &storage));
        let own = Width::of(P::words()).unwrap();
        let wider = [9, MAX_WORDS].map(|driver| Width { driver, ..own });
        for width in std::iter::once(own).chain(wider.into_iter().filter(|_| padded)) {
            let run = ClaimSearch { model: name, request: &request, storage: &storage };
            let got = message(run_in(width, Arc::new(facts::<P>()), Arc::new(Mirror::<P>::new()), run));
            assert_eq!(got, want, "{name}: {:?}, {table:?}, {width:?}", request.search);
        }
    }

    #[test]
    fn diehard_matches_on_every_table_and_width() {
        let _runtime = crate::rt::test_support::runtime_alone();
        same::<generated::trace_diehard::Params>(true);
    }

    #[test]
    fn multiword_values_deadlocks_and_overflows_match() {
        let _runtime = crate::rt::test_support::runtime_alone();
        same::<generated::trace_rich::Params>(true);
        same::<generated::trace_values::Params>(false);
        same::<generated::trace_deadlock::Params>(false);
        same::<generated::trace_twoinv::Params>(false);
        same::<generated::trace_hanoi::Params>(false);
        same::<div::Params>(false);
        same_searches::<generated::ewd998_n3::Params>(false);
    }

    #[test]
    fn pruned_checks_and_traces_match() {
        let _runtime = crate::rt::test_support::runtime_alone();
        same::<pruned::Params>(true);
        same::<family::Params>(false);
        same::<generated::trace_pruned_init::Params>(false);
        same::<generated::spill_all_pruned::Params>(false);
    }

    #[test]
    fn liveness_matches() {
        let _runtime = crate::rt::test_support::runtime_alone();
        same::<generated::live_weak::Params>(false);
        same::<generated::live_unfair::Params>(false);
        same::<generated::live_stayslow::Params>(false);
        same::<generated::live_eachdone::Params>(false);
        same::<generated::live_loop::Params>(false);
        same::<generated::live_anglestutter::Params>(false);
    }

    #[test]
    fn a_wide_search_needs_the_second_fingerprint() {
        let _runtime = crate::rt::test_support::runtime_alone();
        let run = |table| search::<generated::trace_diehard::Params>(&Storage { table, ..Default::default() }, |_, code| code.entry.fingerprint_hi = None);
        let error = refusal(run(StorageTable::Wide));
        assert!(error.contains("the compiled model has no second fingerprint"), "{error}");
        assert!(run(StorageTable::Exact).is_ok());
    }

    type Counter = generated::live_counter::Params;

    /// The live counter's own state at `s`
    fn counter(s: *const u64) -> u64 {
        // SAFETY: the host passes a readable state of one word
        unsafe { *s }
    }

    unsafe extern "C" fn parity(s: *const u64) -> u64 {
        1 + counter(s) % 2
    }

    #[test]
    fn view_cycle_cannot_close_on_an_alias() {
        let _runtime = crate::rt::test_support::runtime_alone();
        // the fair counter reaches 3, but the view sends 1 -> 2 back to the view of 0
        let why = refusal(search::<Counter>(&Storage::default(), |facts, code| {
            facts.view = true;
            code.entry.fingerprint = parity;
        }));
        assert!(why.contains("VIEW"), "{why}");
    }

    #[test]
    fn view_ring_checks_actions_on_the_second_trip() {
        let _runtime = crate::rt::test_support::runtime_alone();
        // evaluate the counter's properties on its parity, so ReachesN never holds
        unsafe extern "C" fn state(s: *const u64, init: bool, out: *mut u64) -> u32 {
            // SAFETY: as this function's own
            unsafe { live_state::<Counter>(&(counter(s) % 2), init, out) }
        }
        unsafe extern "C" fn tableau(s: *const u64, out: *mut u64) -> u32 {
            // SAFETY: as this function's own
            unsafe { live_tableau::<Counter>(&(counter(s) % 2), out) }
        }
        unsafe extern "C" fn changed(s: *const u64, t: *const u64, real: bool, out: *mut u64) -> u32 {
            // SAFETY: as this function's own, whose `out` holds every step atom's bit
            unsafe {
                let err = live_step::<Counter>(s, t, real, out);
                if counter(s) == 2 {
                    *out ^= 2;
                }
                err
            }
        }
        let ring = |mismatch| {
            search::<Counter>(&Storage::default(), |facts, code| {
                facts.view = true;
                code.entry.fingerprint = parity;
                let live = code.live_entry();
                live.state = state;
                live.tableau = Some(tableau);
                live.init = None;
                if mismatch {
                    live.step = changed;
                }
            })
        };
        assert_eq!(lasso(&ring(false).unwrap()), (0, 4));
        let why = refusal(ring(true));
        assert!(why.contains("VIEW"), "{why}");
    }

    /// A VIEW's liveness runs on the graph of views, as TLC's does, unless the model also has
    /// SYMMETRY, whose liveness pass walks single states
    #[test]
    fn a_views_liveness_runs_on_the_graph_of_views() {
        let _runtime = crate::rt::test_support::runtime_alone();
        type P = generated::live_loop::Params;
        let storage = |table| Storage { table, ..Default::default() };
        // the fingerprint is the model's own, so the graph of views is the graph of states, and
        // WF_x(Step) rules out stuttering, so both give TLC's 0 -> 1 -> 2 back to x = 1
        // (`regress/live_loop-w1.log`)
        let states = claim::<P>(&request::<P>(Search::Bfs), &storage(StorageTable::Exact)).unwrap();
        assert_eq!(lasso(&states), (1, 2));
        for table in [StorageTable::Exact, StorageTable::Wide] {
            let views = search::<P>(&storage(table), |facts, _| facts.view = true).unwrap();
            let mut want = states.claim().outcome().clone();
            let SearchExit::Bfs(BfsExit::LassoStop(found)) = &mut want else { panic!("{want:?}") };
            let close = &found.lasso.nodes[found.lasso.close_to as usize];
            found.lasso.views = Some(ViewTurns { nodes: 2, arrival: close.state.clone() });
            assert_eq!(views.claim().outcome(), &want, "{table:?}");
        }
        let why = refusal(search::<P>(&storage(StorageTable::Exact), |facts, _| (facts.view, facts.symmetry) = (true, true)));
        assert!(why.contains("temporal PROPERTIES with both VIEW and SYMMETRY"), "{why}");
    }

    #[test]
    fn a_view_with_tableau_atoms_needs_the_code_that_tests_them_alone() {
        let _runtime = crate::rt::test_support::runtime_alone();
        type P = generated::live_loop::Params;
        let run = |view| {
            search::<P>(&Storage::default(), |facts, code| {
                facts.view = view;
                facts.liveness.as_mut().unwrap().tableau_atoms = Some(vec![0]);
                code.live_entry().tableau = None;
            })
        };
        assert_eq!(run(true).unwrap_err().to_string(), "the model checks liveness under its VIEW and its atoms do not test the tableaux's alone");
        assert_eq!(lasso(&run(false).unwrap()), (1, 2));
    }

    /// TLC finishes Init's TLCSet before it checks an invariant on the state Init made, so an
    /// invariant reading the register holds only if the start ran first
    #[test]
    fn startup_registers_are_set_before_the_first_check() {
        unsafe extern "C" fn register_is_set(_: *const u64) -> u32 {
            u32::from(!(crate::rt::reg_has(0, 1) && crate::rt::reg_get(0, 1) == 42))
        }
        let _runtime = crate::rt::test_support::runtime_alone();
        let run = |start| {
            let exit = search::<Diehard>(&Storage::default(), |facts, code| {
                facts.invariant_names = vec!["Set".into()];
                facts.runtime = Some(ModelRuntime { one_worker: false, prints: false, recovery: None });
                code.entry.invariants_hold = register_is_set;
                code.entry.invariant_failed = None;
                code.start = start;
            });
            exit.unwrap().claim().outcome().clone()
        };
        let set = run(|| {
            crate::rt::reg_set(true, 0, 1, 42);
        });
        assert!(matches!(set, SearchExit::Bfs(BfsExit::Finished { .. } | BfsExit::Recorded(_))), "{set:?}");
        let unset = run(|| ());
        assert!(matches!(unset, SearchExit::Bfs(BfsExit::InitFailure(_))), "{unset:?}");
    }

    fn unanswered() -> [ArenaUnanswered; 2] {
        [ArenaUnanswered::Unsettled("declined: x < y".into()), ArenaUnanswered::Internal("no value for arena handle 0".into())]
    }

    type Diehard = generated::trace_diehard::Params;

    #[test]
    fn a_search_with_an_unanswered_arena_operation_gives_no_answer() {
        let _runtime = crate::rt::test_support::runtime_alone();
        let run = |why| {
            let exit = search::<Diehard>(&Storage::default(), |_, code| code.arena = Some(Arena(why))).unwrap();
            exit.claim().outcome().clone()
        };
        let [declined, invalid] = unanswered();
        assert!(matches!(run(None), SearchExit::Bfs(_)));
        assert!(
            matches!(run(Some(declined)), SearchExit::Stopped(EngineStop { reason: Stop::Unsettled { reason, .. }, .. }) if reason.as_str() == "declined: x < y")
        );
        assert!(
            matches!(run(Some(invalid)), SearchExit::Stopped(EngineStop { reason: Stop::Internal { message }, .. }) if message.as_str() == "no value for arena handle 0")
        );
    }

    #[test]
    fn a_matched_log_with_an_unanswered_arena_operation_gives_no_answer() {
        use crate::conform::{Match, MatchOptions, observe::RawLog};
        let _runtime = crate::rt::test_support::runtime_alone();
        let log = RawLog::parse("{}").unwrap();
        let options = MatchOptions { hidden: 0, no_stutter: false, no_invariants: false, max_frontier: 10, nearest: 1, behavior: false };
        let run = |why| {
            let code = Mirror::<Diehard> { arena: Some(Arena(why)), ..Mirror::new() };
            conform_alone(Arc::new(facts::<Diehard>()), Arc::new(code), Match { log: &log, options: &options, skip_liveness: true })
        };
        let [declined, invalid] = unanswered();
        assert_eq!(run(None).unwrap()["conform"]["matched"], 1);
        let stop = run(Some(declined)).unwrap();
        assert_eq!(stop["status"], "incomplete");
        assert!(stop.get("conform").is_none());
        let error = run(Some(invalid)).expect_err("an invalid handle is an internal error").to_string();
        assert!(error.contains("no value for arena handle 0"), "{error}");
    }

    #[test]
    fn a_zero_fingerprint_stops_the_run() {
        unsafe extern "C" fn zero(_: *const u64) -> u64 {
            0
        }
        let _runtime = crate::rt::test_support::runtime_alone();
        let run = || search::<Diehard>(&Storage::default(), |_, code| code.entry.fingerprint = zero);
        assert!(std::panic::catch_unwind(std::panic::AssertUnwindSafe(run)).is_err());
    }
}
