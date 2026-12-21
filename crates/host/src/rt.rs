//! The checker's side of TLC's runtime operators: what a generated model calls as it runs
//! `TLCGet("level")`, `TLCGet(i)`, `TLCSet(i, v)`, `RandomElement`, `Print` and `PrintT`
//!
//! A model compiled into the runner calls these functions as `rt::name(..)`; a model built
//! outside it calls them through [`HOOKS`], the model ABI's `ws_runtime` table. The JIT
//! imports [`draw`] separately so an older table never supplies an absent entry
//!
//! The drivers say which level they
//! expand ([`set_level`], or [`set_thread_level`] for a search whose threads are at different
//! depths), mark where each state's expansion starts ([`expand_begin`], which the model
//! calls), and mute the effects while they explore again to rebuild a trace ([`mute`]);
//! [`begin`] readies the registers for a search, and [`replay_from_start`] for exploring its
//! states again in the same order
//!
//! Init's effects, which the generator evaluated, the model does again as a run starts
//! (`rt_start`), each numbered by its place in Init's order. [`record_start`] keeps them
//! instead, and a search does them as TLC does, each once the initial states generated before
//! it are checked ([`start_through`]), and the rest once Init is checked ([`start_rest`])
//!
//! A print is built a piece at a time, `pr_begin`, then text and integers, then `pr_end`,
//! which pretty-prints each value as TLC does (`tlc2.pprint`, 80 columns) and writes the line
//! to stdout as `print: <line>`, one per line of the text, so the line is whole whatever the
//! other threads print. Each piece carries the condition the model evaluated it under, and
//! the print or register write the number the generator gave it, so one evaluated in a
//! prefix that several of Next's branches share is done once per state, as TLC does it

use std::cell::RefCell;
use std::collections::{BTreeMap, VecDeque};
use std::num::NonZeroU32;
use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, AtomicI64, AtomicU8, AtomicU64, Ordering};

use warpspec_abi::{CHECK_EFFECT, effect_io};

/// Runtime operations visible when TLC recovers a behavior
#[derive(Clone, Copy, Debug)]
pub struct RecoveryEffects {
    /// Number of register seeds recorded before Init
    pub seeds: usize,
    /// Whether Init reads registers instead of producing fixed values
    pub init_reads: bool,
    /// Last effect number through each action, ALL_NUMBERED_EFFECTS for all, empty for pure Next
    pub through: &'static [u32],
}

/// What a driver reads about a model that runs TLC's runtime operators
#[derive(Clone, Copy, Debug)]
pub struct RuntimeMeta {
    /// The search runs on one worker, as the model writes TLC's registers or draws as it
    /// searches; Init's writes, and the search's reads and prints, leave it false
    pub one_worker: bool,
    /// The search prints with Print or PrintT, so one worker checks in TLC's order; Init's
    /// prints alone, which `start` records and [`init_prints`] reports, leave it false
    pub prints: bool,
    /// Absent when an older model cannot separate recovery effects from checks
    pub recovery: Option<RecoveryEffects>,
    /// Replays what Init printed and set, which the generator evaluated
    pub start: fn(),
}

impl RuntimeMeta {
    /// Refuse speculative callbacks before entry. The model ABI cannot
    /// intercept a register access or unrecorded observation once it starts
    pub(crate) fn check_probe(self, probe: &mut warpspec_abi::ProbeLedger) {
        use warpspec_abi::{DeniedEffect, effect_gate::Observation};
        probe.deny(if self.one_worker {
            DeniedEffect::RegisterWrite
        } else if self.prints {
            DeniedEffect::Print
        } else {
            DeniedEffect::Observation(Observation::Nondeterministic)
        });
    }
}

/// How many prints, draws and register writes have happened, so a driver can tell whether a state's
/// expansion did any
pub fn effects() -> u64 {
    EFFECTS.load(Ordering::Relaxed)
}

/// The highest recorded Init effect number a search may replay before checking an initial state,
/// produced by [`InitReplay::effects_through`](crate::generated::InitReplay::effects_through)
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EffectCut(u64);

impl EffectCut {
    /// Every recorded Init effect through `at`
    pub(crate) const fn through(at: u64) -> Self {
        Self(at)
    }

    /// Every recorded Init effect, regardless of its number
    pub(crate) const ALL: Self = Self(u64::MAX);
}

/// The level of the states the search expands, for every thread without its own
static LEVEL: AtomicI64 = AtomicI64::new(0);
/// Which effects are muted while the drivers explore again, a `Mute` as a byte
static MUTED: AtomicU8 = AtomicU8::new(Mute::Off as u8);
/// TLC's registers
static REGS: Mutex<BTreeMap<i64, i64>> = Mutex::new(BTreeMap::new());
/// The registers as the search started, once Init had set them
static START: Mutex<BTreeMap<i64, i64>> = Mutex::new(BTreeMap::new());
/// Committed effects so far, which a walk compares around a state's expansion
static EFFECTS: AtomicU64 = AtomicU64::new(0);

fn committed() {
    let _ = EFFECTS.try_update(Ordering::Relaxed, Ordering::Relaxed, |n| n.checked_add(1));
}

/// Init's effects [`record_start`] kept, preserved so a replay from Init can step through them
/// again in Init's order even when Init halted on a failure
static INIT_EFFECTS: Mutex<Vec<(u64, Effect)>> = Mutex::new(Vec::new());
/// Whether this run applies Init's effects in Init's order rather than upfront before checking
static INIT_IN_ORDER: AtomicBool = AtomicBool::new(false);
/// Init's effects [`record_start`] kept and the search has yet to do, in order, each with its
/// place in Init's order
static PENDING: Mutex<VecDeque<(u64, Effect)>> = Mutex::new(VecDeque::new());

/// An effect of Init the model's start does
#[derive(Clone, Debug, PartialEq, Eq)]
enum Effect {
    /// A print's line
    Print(String),
    /// `TLCSet(i, v)`
    Set(i64, i64),
}

/// Which effects happen while the drivers explore states again
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum Mute {
    /// Every effect happens, as in the search
    Off,
    /// Prints do not, register writes do: exploring the states again in the search's order
    /// gives each state the registers the search read there
    Prints,
    /// Nothing prints or writes a register
    All,
}

#[derive(Clone, Copy, Default)]
enum ActionReplay {
    #[default]
    Search,
    Through(u32),
    Unplaced,
}

/// An input a numbered site consumed while expanding one state. Unnumbered (0) reads and
/// draws happen afresh on each evaluation, as an invariant's do, so no expansion saves them
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Observation {
    Register { fx: u64, key: i64, value: Option<i64> },
    Draw { fx: u64, bound: NonZeroU32, index: u32 },
}

impl Observation {
    fn fx(self) -> u64 {
        match self {
            Observation::Register { fx, .. } | Observation::Draw { fx, .. } => fx,
        }
    }
}

#[derive(Clone, Default)]
enum Inputs {
    #[default]
    Live,
    Saved(ExpansionReads),
    Missing,
}

/// Scratch space for the context-free model hooks on one worker
#[derive(Default)]
struct Worker {
    level: Option<i64>,
    cut: ActionReplay,
    recovery_lines: Option<Vec<String>>,
    done: Vec<u64>,
    reads: Vec<Observation>,
    inputs: Inputs,
    draws: Option<Box<dyn FnMut(NonZeroU32) -> u32>>,
    shadow: Option<BTreeMap<i64, i64>>,
    print: Print,
    recording: Option<Vec<(u64, Effect)>>,
    /// What a rehearsal ([`rehearse`]) mutes on this thread in place of [`MUTED`], so it
    /// neither mutes nor wakes the other workers, nor clears a halt they share
    mute: Option<Mute>,
    /// A rehearsal's own copy of [`PENDING`], which it steps through without the search
    /// losing the effects it has yet to do
    pending: Option<VecDeque<(u64, Effect)>>,
}

thread_local! {
    static HOOK_STATE: RefCell<Worker> = const { RefCell::new(Worker {
        level: None,
        cut: ActionReplay::Search,
        recovery_lines: None,
        done: Vec::new(),
        reads: Vec::new(),
        inputs: Inputs::Live,
        draws: None,
        shadow: None,
        print: Print { on: false, fx: 0, parts: Vec::new(), cur: Vec::new() },
        recording: None,
        mute: None,
        pending: None,
    }) };
}

fn worker<T>(f: impl FnOnce(&mut Worker) -> T) -> T {
    HOOK_STATE.with_borrow_mut(f)
}

effect_io!(runner);

#[derive(Default)]
struct Print {
    /// Whether the print happens
    on: bool,
    /// Its number, the place in Init's order of a print the model's start records
    fx: u64,
    /// The values done so far, as TLC's one-line text
    parts: Vec<String>,
    /// The value being built
    cur: Vec<u8>,
}

/// Sets the level of the states the search expands next: 0 while it checks the initial
/// states, which are level 1, then the level of the states it expands
pub fn set_level(level: u64) {
    LEVEL.store(level as i64, Ordering::Relaxed);
}

/// Sets the level this thread expands at, or `None` to follow [`set_level`]
pub fn set_thread_level(level: Option<u64>) {
    worker(|w| w.level = level.map(|l| l as i64));
}

/// Run a diagnostic expansion at its original depth without changing the search level
pub(crate) fn at_level<T>(level: u64, f: impl FnOnce() -> T) -> T {
    struct Restore(Option<i64>);
    impl Drop for Restore {
        fn drop(&mut self) {
            worker(|w| w.level = self.0);
        }
    }
    let _restore = Restore(worker(|w| w.level.replace(level as i64)));
    f()
}

/// Mutes effects while the drivers explore states again, as to rebuild a trace, so nothing
/// prints twice; returns what was muted before. Inside a rehearsal ([`rehearse`]) it mutes
/// this thread's rehearsal alone
pub fn mute(m: Mute) -> Mute {
    if let Some(was) = worker(|w| w.mute.as_mut().map(|cur| std::mem::replace(cur, m))) {
        return was;
    }
    mute_all(m)
}

/// Mutes every worker, whatever this thread rehearses
fn mute_all(m: Mute) -> Mute {
    as_mute(MUTED.swap(m as u8, Ordering::Relaxed))
}

fn as_mute(byte: u8) -> Mute {
    match byte {
        0 => Mute::Off,
        1 => Mute::Prints,
        _ => Mute::All,
    }
}

/// Stops the search's effects at its first failure, where TLC stops: nothing after it prints
/// or writes a register, and the search admits no more states
pub fn halt() {
    mute(Mute::All);
}

/// `f` checking again states the search already checked, as the compact set's filter checks the
/// invariants its expansion checked, with none of their prints, which the first check did. A
/// halt the first check or `f` met stays. `f` owns the phase and may spread its checks over
/// workers of its own, which no rehearsal on this thread reaches, so their prints are muted
/// for every worker until `f` returns
pub fn again<T>(f: impl FnOnce() -> T) -> T {
    if halted() {
        return f();
    }
    let Ok(previous) = MUTED.try_update(Ordering::Relaxed, Ordering::Relaxed, |m| {
        (m != Mute::All as u8).then_some(Mute::Prints as u8)
    }) else { return f(); };
    let unmute = Unmute(as_mute(previous));
    let (out, stop) = rehearse(|| (f(), halted()));
    if stop { halt(); }
    drop(unmute);
    out
}

/// Every worker's mute from before [`again`], put back once `f` returns or unwinds, so a
/// panicking check leaves no worker muted that was not. A halt a worker met meanwhile stays
struct Unmute(Mute);

impl Drop for Unmute {
    fn drop(&mut self) {
        // never open a window for a worker to print or write after a halt
        let _ = MUTED.compare_exchange(Mute::Prints as u8, self.0 as u8, Ordering::Relaxed, Ordering::Relaxed);
    }
}

/// Whether the search has stopped at a failure, which [`begin`] clears
pub fn halted() -> bool {
    muted() == Mute::All
}

fn muted() -> Mute {
    worker(|w| muted_in(w))
}

/// What is muted on the thread `w` holds: its rehearsal's mute, else every worker's
fn muted_in(w: &Worker) -> Mute {
    w.mute.unwrap_or_else(|| as_mute(MUTED.load(Ordering::Relaxed)))
}

/// `f` over Init's effects the search has yet to do: a rehearsal's own copy, else the search's
fn pending<T>(f: impl FnOnce(&mut VecDeque<(u64, Effect)>) -> T) -> T {
    HOOK_STATE.with_borrow_mut(|w| match &mut w.pending {
        Some(own) => f(own),
        None => f(&mut PENDING.lock().unwrap_or_else(|e| e.into_inner())),
    })
}

fn regs() -> std::sync::MutexGuard<'static, BTreeMap<i64, i64>> {
    REGS.lock().unwrap_or_else(|e| e.into_inner())
}

/// Readies the registers for a search: none set, as in a new TLC run, until the model's
/// start replays what Init set, and effects unmuted; `started` then records them for
/// [`replay_from_start`]
pub fn begin() {
    HOOK_STATE.take();
    regs().clear();
    START.lock().unwrap_or_else(|e| e.into_inner()).clear();
    INIT_EFFECTS.lock().unwrap_or_else(|e| e.into_inner()).clear();
    PENDING.lock().unwrap_or_else(|e| e.into_inner()).clear();
    INIT_IN_ORDER.store(false, Ordering::Relaxed);
    mute(Mute::Off);
}

/// Records whether the search runs Init's effects in Init's order (`start_through`), so
/// [`replay_from_init`] replays them from the beginning of Init rather than restoring `START`
pub fn set_init_in_order(in_order: bool) {
    INIT_IN_ORDER.store(in_order, Ordering::Relaxed);
}

/// Records the registers as the search starts, after the model's start ran
pub fn started() {
    // a rehearsal can complete Init after the live search has changed the registers
    if worker(|w| w.shadow.is_some()) { return; }
    *START.lock().unwrap_or_else(|e| e.into_inner()) = regs().clone();
}

/// Puts the registers back to how the search started, to explore its states again in its
/// order with register writes on ([`Mute::Prints`])
pub fn replay_from_start() {
    restore(&START.lock().unwrap_or_else(|e| e.into_inner()));
    pending(VecDeque::clear);
}

/// Puts the registers back to the beginning of a trace replay: before Init's effects when the
/// search applied them in Init's order (reloading [`PENDING`] so `start_through` steps through
/// them again), else at `START`
pub fn replay_from_init() {
    if INIT_IN_ORDER.load(Ordering::Relaxed) {
        restore(&BTreeMap::new());
        let saved = INIT_EFFECTS.lock().unwrap_or_else(|e| e.into_inner()).clone();
        pending(|p| *p = saved.into());
    } else {
        replay_from_start();
    }
}

/// `f` as a rehearsal of the search's next steps, with no lasting effect: nothing prints, and
/// register writes, Init's recorded effects done as `f` passes them and this thread's effects
/// and reads already done for the state it expands all happen, so `f` reads the registers the
/// search will read there, but are as they were once `f` returns. All of it stays on this
/// thread: the registers, Init's effects yet to do and what is muted are its own copies, so
/// the other workers print, write and stop as they would without it, and a halt they share
/// stays
pub fn rehearse<T>(f: impl FnOnce() -> T) -> T {
    struct Restore(Worker);
    impl Drop for Restore {
        fn drop(&mut self) {
            HOOK_STATE.set(std::mem::take(&mut self.0));
        }
    }
    // a rehearsal has private registers and cannot reach the live draw source
    let mut copy = Worker {
        shadow: Some(snapshot()),
        mute: Some(Mute::Prints),
        pending: Some(pending(|p| p.clone())),
        ..Worker::default()
    };
    worker(|w| {
        copy.level = w.level;
        copy.cut = w.cut;
        copy.inputs.clone_from(&w.inputs);
        copy.done.clone_from(&w.done);
        copy.reads.clone_from(&w.reads);
    });
    let _restore = Restore(HOOK_STATE.replace(copy));
    f()
}

/// The registers now, to put back with [`restore`]
pub fn snapshot() -> BTreeMap<i64, i64> {
    worker(|w| w.shadow.clone()).unwrap_or_else(|| regs().clone())
}

/// Sets the registers to `r`
pub fn restore(r: &BTreeMap<i64, i64>) {
    worker(|w| match &mut w.shadow {
        Some(copy) => copy.clone_from(r),
        None => regs().clone_from(r),
    });
}

fn write_register(key: i64, value: i64) {
    worker(|w| match &mut w.shadow {
        Some(copy) => copy.insert(key, value),
        None => regs().insert(key, value),
    });
}

/// Effect `fx` at iteration `i` of a runtime loop over interned values, which evaluates the
/// effect once per iteration: a number of its own for each iteration, which the slots that
/// share the loop still share. The top bit keeps it apart from the generator's numbers and 0
pub fn fx_at(fx: u64, i: u64) -> u64 {
    // splitmix64's finalizer over the pair
    let mut z = fx.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ i.wrapping_add(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    (z ^ (z >> 31)) | (1 << 63)
}

/// Whether effect `fx` happens now: 0 always does, another only the first time while
/// expanding one state
fn fresh(fx: u64) -> bool {
    worker(|w| w.fresh(fx))
}

impl Worker {
    fn fresh(&mut self, fx: u64) -> bool {
        match self.cut {
            ActionReplay::Through(0) | ActionReplay::Unplaced => return false,
            ActionReplay::Through(warpspec_abi::trace_recovery::ALL_NUMBERED_EFFECTS) if fx != 0 => {}
            // a loop identity no longer names the action that supplied it
            ActionReplay::Through(_) if fx & (1 << 63) != 0 => {
                self.cut = ActionReplay::Unplaced;
                return false;
            }
            ActionReplay::Through(cut) if fx == 0 || fx > u64::from(cut) => return false,
            ActionReplay::Search | ActionReplay::Through(_) => {}
        }
        if fx == 0 { return true; }
        if self.done.contains(&fx) { return false; }
        self.done.push(fx);
        true
    }
}

/// `TLCGet("level")` where the model expands a state: that state's level
pub fn level() -> i64 {
    worker(|w| w.level)
        .unwrap_or_else(|| LEVEL.load(Ordering::Relaxed))
}

/// Starts the expansion of a state
pub fn expand_begin() -> u64 {
    worker(|w| {
        w.done.clear();
        w.reads.clear();
    });
    0
}

/// Inputs consumed by an expansion, in evaluation order, including shared prefixes
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExpansionReads {
    level: i64,
    reads: Vec<Observation>,
}

impl ExpansionReads {
    /// Save one expansion's observations for a diagnostic walk
    pub fn current() -> Self {
        Self { level: level(), reads: worker(|w| w.reads.clone()) }
    }

    /// Rebuild this expansion with no visible effects, refusing any unsaved input. Each
    /// numbered site sees what it saw in the search, whichever slots the rebuild walks and in
    /// whatever order; a site that consumes another input than it saved, or one never saved,
    /// makes the rebuild `None`. An unnumbered read sees only what the rebuild itself wrote:
    /// the search read the live registers there, which later states may have changed since,
    /// so one the rebuild did not write makes it `None` too
    pub fn replay<T>(&self, run: impl FnOnce() -> T) -> Option<T> {
        rehearse(|| {
            expand_begin();
            worker(|w| {
                w.shadow = Some(BTreeMap::new());
                w.level = Some(self.level);
                // a rebuild nested in a recovery's action cut still rebuilds the whole expansion
                w.cut = ActionReplay::Search;
                w.inputs = Inputs::Saved(self.clone());
            });
            let result = run();
            worker(|w| matches!(w.inputs, Inputs::Saved(_))).then_some(result)
        })
    }

    /// What site `fx` consumed in the search; numbered sites consume once per expansion
    fn at(&self, fx: u64) -> Option<Observation> {
        self.reads.iter().copied().find(|o| o.fx() == fx)
    }
}

/// Register `i` as read `fx`: read once per state expanded for a read numbered `fx`, which
/// the slots that share it see alike, and afresh for 0
fn read(fx: u64, i: i64) -> Option<i64> {
    worker(|w| {
        if fx == 0 {
            return match &w.inputs {
                Inputs::Live => current(w, i),
                // a rebuild's registers start empty, so they hold only what it wrote
                Inputs::Saved(_) => match w.shadow.as_ref().and_then(|own| own.get(&i)) {
                    Some(&v) => Some(v),
                    None => {
                        w.inputs = Inputs::Missing;
                        None
                    }
                },
                Inputs::Missing => None,
            };
        }
        let seen = w.reads.iter().find_map(|o| match *o {
            Observation::Register { fx: n, key, value } if (n, key) == (fx, i) => Some(value),
            Observation::Register { .. } | Observation::Draw { .. } => None,
        });
        if let Some(v) = seen { return v; }
        let v = match &w.inputs {
            Inputs::Live => current(w, i),
            Inputs::Saved(saved) => match saved.at(fx) {
                Some(Observation::Register { key, value, .. }) if key == i => value,
                Some(Observation::Register { .. } | Observation::Draw { .. }) | None => {
                    w.inputs = Inputs::Missing;
                    return None;
                }
            },
            Inputs::Missing => return None,
        };
        w.reads.push(Observation::Register { fx, key: i, value: v });
        v
    })
}

/// Register `i` now. While [`record_start`] keeps the model's start's writes for the search
/// to do later, the start reads the last value it wrote to `i` itself: TLC evaluates the
/// ASSUMEs and Init in order, so a read after a write sees it, and a value the start computes
/// from it is the one recorded, which a replay of the recorded writes cannot fix afterwards
fn current(w: &Worker, i: i64) -> Option<i64> {
    let written = w.recording.as_ref().and_then(|kept| {
        kept.iter().rev().find_map(|(_, e)| match *e {
            Effect::Set(j, v) if j == i => Some(v),
            _ => None,
        })
    });
    written.or_else(|| match &w.shadow {
        Some(copy) => copy.get(&i).copied(),
        None => regs().get(&i).copied(),
    })
}

/// Install the search worker's element index stream after [`begin`]
pub fn set_draw_source(source: impl FnMut(NonZeroU32) -> u32 + 'static) {
    worker(|w| w.draws = Some(Box::new(source)));
}

/// Draw once per numbered site, or return `u32::MAX` for an unavailable element
/// (empty set, missing stream or missing replay input). A rebuild ([`ExpansionReads::replay`])
/// gives a numbered site the index it drew in the search, and refuses an unnumbered draw, a
/// site that saved none, or one that draws from a set of another size, an empty one included
pub extern "C" fn draw(fx: u64, bound: u32) -> u32 {
    let bound = NonZeroU32::new(bound);
    worker(|w| {
        let seen = w.reads.iter().find_map(|o| match *o {
            Observation::Draw { fx: n, bound: size, index } if fx != 0 && n == fx && Some(size) == bound => Some(index),
            Observation::Register { .. } | Observation::Draw { .. } => None,
        });
        if let Some(index) = seen { return index; }
        let (bound, index) = match &w.inputs {
            // no expansion saves an unnumbered draw, an empty set's included
            Inputs::Saved(_) if fx == 0 => {
                w.inputs = Inputs::Missing;
                return u32::MAX;
            }
            Inputs::Saved(saved) => match (saved.at(fx), bound) {
                (Some(Observation::Draw { bound: size, index, .. }), Some(bound)) if size == bound => (bound, index),
                // the search met the same empty set here and drew nothing
                (None, None) => return u32::MAX,
                (Some(Observation::Register { .. } | Observation::Draw { .. }) | None, Some(_) | None) => {
                    w.inputs = Inputs::Missing;
                    return u32::MAX;
                }
            },
            Inputs::Live => {
                let Some(bound) = bound else { return u32::MAX };
                if muted_in(w) != Mute::Off || w.recording.is_some() || w.draws.is_none() || !w.fresh(fx) { return u32::MAX; }
                let index = w.draws.as_mut().expect("a live draw source")(bound);
                if index >= bound.get() { return u32::MAX; }
                committed();
                (bound, index)
            }
            Inputs::Missing => return u32::MAX,
        };
        if fx != 0 {
            w.reads.push(Observation::Draw { fx, bound, index });
        }
        index
    })
}

/// Whether register `i` is set, as read `fx`
pub fn reg_has(fx: u64, i: i64) -> bool {
    read(fx, i).is_some()
}

/// Register `i` as read `fx`, 0 when it is not set, which the model checks first with
/// [`reg_has`]
pub fn reg_get(fx: u64, i: i64) -> i64 {
    read(fx, i).unwrap_or(0)
}

/// Keeps `e`, numbered `fx`, when [`record_start`] runs the model's start; else gives it back
/// to do now
fn record(fx: u64, e: Effect) -> Option<Effect> {
    worker(|w| match w.recording.as_mut() {
        Some(r) => {
            r.push((fx, e));
            None
        }
        None => Some(e),
    })
}

/// Whether [`record_start`] is running the model's start on this thread
fn recording() -> bool {
    worker(|w| w.recording.is_some())
}

fn collect_start(start: impl FnOnce()) -> Vec<(u64, Effect)> {
    struct Restore(Option<Vec<(u64, Effect)>>);
    impl Drop for Restore {
        fn drop(&mut self) {
            worker(|w| w.recording = self.0.take());
        }
    }
    let _restore = Restore(worker(|w| w.recording.replace(Vec::new())));
    start();
    worker(|w| w.recording.take()).expect("startup records its effects")
}

/// Runs the model's start, `start`, keeping Init's effects rather than doing them, for the
/// search to do in Init's order with [`start_through`] and [`start_rest`]
pub fn record_start(start: fn()) {
    let done = collect_start(start);
    *INIT_EFFECTS.lock().unwrap_or_else(|e| e.into_inner()) = done.clone();
    pending(|p| *p = done.into());
}

/// Does Init's recorded effects numbered at most `cut`, computed from the initial state's place
/// in Init's order through [`InitReplay::effects_through`](crate::generated::InitReplay::effects_through):
/// TLC does them as it generates that state or those before it. What is muted is dropped, as a
/// halted search does nothing after its failure
pub(crate) fn start_through(cut: EffectCut) {
    loop {
        let next = pending(|p| match p.front() {
            Some(&(fx, _)) if fx & !CHECK_EFFECT <= cut.0 => p.pop_front(),
            _ => None,
        });
        match next {
            Some((_, e)) => start_effect(e),
            None => return,
        }
    }
}

/// Does Init's own recorded effects, in order, and leaves the CONSTRAINT's on its states
/// ([`CHECK_EFFECT`]) for [`start_through`] as the search checks each state: TLC's `-dfid`
/// computes all of Init before it checks any state
pub(crate) fn start_init_own() {
    let own: Vec<(u64, Effect)> = pending(|p| {
        let (own, checks): (Vec<_>, Vec<_>) = p.drain(..).partition(|&(fx, _)| fx & CHECK_EFFECT == 0);
        *p = checks.into();
        own
    });
    for (_, e) in own {
        start_effect(e);
    }
}

/// Does one of Init's recorded effects, unless it is muted
fn start_effect(e: Effect) {
    match e {
        Effect::Print(line) => {
            if muted() == Mute::Off {
                print_line(&line);
            }
        }
        Effect::Set(i, v) => {
            if muted() != Mute::All {
                write_register(i, v);
            }
        }
    }
}

/// Whether the model's start, `start`, prints a line: what the ASSUMEs and Init print, which
/// [`RuntimeMeta::prints`] leaves out. It records the start's effects on this thread and does
/// none of them, so a driver may ask before the search begins
pub fn start_prints(start: fn()) -> bool {
    collect_start(start).iter().any(|(_, e)| matches!(e, Effect::Print(_)))
}

/// Whether Init's effects, as [`record_start`] kept them, write a register past the first
/// `seeds`, which startup set before Init
pub fn init_writes(seeds: usize) -> bool {
    INIT_EFFECTS.lock().unwrap_or_else(|e| e.into_inner()).iter().skip(seeds).any(|(_, e)| matches!(e, Effect::Set(..)))
}

/// Whether Init's effects, as [`record_start`] kept them, print a line
pub fn init_prints() -> bool {
    INIT_EFFECTS.lock().unwrap_or_else(|e| e.into_inner()).iter().any(|(_, e)| matches!(e, Effect::Print(_)))
}

/// Does the rest of Init's recorded effects, once the search has checked Init's states
pub fn start_rest() {
    start_through(EffectCut::ALL);
}

/// `TLCSet(i, v)` where `on`
pub fn reg_set(on: bool, fx: u64, i: i64, v: i64) -> u64 {
    if on && record(fx, Effect::Set(i, v)).is_some() && muted() != Mute::All && fresh(fx) {
        if muted() == Mute::Off { committed(); }
        write_register(i, v);
    }
    0
}

/// Starts a print, which happens where `on`
pub fn pr_begin(on: bool, fx: u64) -> u64 {
    // checked last, as `fresh` records the effect done; the model's start keeps every print
    // it reaches, muted or not, as the search does them later
    let on = on && (recording() || (muted() == Mute::Off && fresh(fx)));
    // a print the start keeps is done later, with Init's other effects
    if on && !recording() {
        committed();
    }
    worker(|w| {
        let p = &mut w.print;
        p.on = on;
        p.fx = fx;
        p.parts.clear();
        p.cur.clear();
    });
    TOK
}

/// Every piece of a print returns this, which the model passes to the next piece so the
/// pieces stay in order
const TOK: u64 = 0;

/// The first `n` bytes of `word`, little-endian, where `on`
pub fn pr_text(_tok: u64, on: bool, word: u64, n: u32) -> u64 {
    worker(|w| {
        let p = &mut w.print;
        if p.on && on {
            let n = (n as usize).min(8);
            p.cur.extend_from_slice(&word.to_le_bytes()[..n]);
        }
    });
    TOK
}

/// Integer `v`, where `on`
pub fn pr_int(_tok: u64, on: bool, v: i64) -> u64 {
    worker(|w| {
        let p = &mut w.print;
        if p.on && on {
            p.cur.extend_from_slice(v.to_string().as_bytes());
        }
    });
    TOK
}

/// Ends `Print`'s first value
pub fn pr_next(_tok: u64, _on: bool) -> u64 {
    worker(|w| {
        let p = &mut w.print;
        let cur = std::mem::take(&mut p.cur);
        p.parts.push(String::from_utf8_lossy(&cur).into_owned());
    });
    TOK
}

/// Ends the print, writing its line
pub fn pr_end(_tok: u64, _on: bool) -> u64 {
    let line = worker(|w| {
        let p = &mut w.print;
        let cur = std::mem::take(&mut p.cur);
        p.parts.push(String::from_utf8_lossy(&cur).into_owned());
        let on = std::mem::replace(&mut p.on, false);
        let parts = std::mem::take(&mut p.parts);
        on.then(|| {
            let line = parts
                .iter()
                .map(|v| ppr(v))
                .collect::<Vec<_>>()
                .join("  ");
            (p.fx, line)
        })
    });
    if let Some((fx, line)) = line
        && let Some(Effect::Print(line)) = record(fx, Effect::Print(line))
    {
        print_line(&line);
    }
    TOK
}

/// A continued search runs on one worker, which can differ from the reporting thread
#[derive(Default)]
pub(crate) struct PrintLog {
    lines: Vec<String>,
    marks: Vec<(usize, warpspec_abi::check_order::ContinueFailure)>,
}

static PRINT_LOG: Mutex<Option<PrintLog>> = Mutex::new(None);
static COLLECTING: AtomicBool = AtomicBool::new(false);

impl PrintLog {
    pub(crate) fn into_lines(self) -> Vec<String> { self.lines }

    pub(crate) fn collect<T>(enabled: bool, run: impl FnOnce() -> T) -> (T, Self) {
        if !enabled { return (run(), Self::default()); }
        struct Capture;
        impl Drop for Capture {
            fn drop(&mut self) {
                COLLECTING.store(false, Ordering::Release);
                PRINT_LOG.lock().unwrap().take();
            }
        }
        *PRINT_LOG.lock().unwrap() = Some(Self::default());
        let capture = Capture;
        COLLECTING.store(true, Ordering::Release);
        let result = run();
        let log = PRINT_LOG.lock().unwrap().take().unwrap();
        drop(capture);
        (result, log)
    }

    pub(crate) fn mark(failure: warpspec_abi::check_order::ContinueFailure) {
        if COLLECTING.load(Ordering::Acquire) && let Some(log) = PRINT_LOG.lock().unwrap().as_mut() {
            log.marks.push((log.lines.len(), failure));
        }
    }

    /// Insert each verified walk at the failure, before the search prints again
    pub(crate) fn emit(self, mut walks: BTreeMap<warpspec_abi::check_order::ContinueFailure, Self>) {
        let mut lines = self.lines.into_iter();
        let mut previous = 0;
        for (position, failure) in self.marks {
            for line in lines.by_ref().take(position - previous) { print_line(&line); }
            previous = position;
            if let Some(walk) = walks.remove(&failure) {
                for line in walk.lines { print_line(&line); }
            }
        }
        for line in lines { print_line(&line); }
    }
}

/// Keep a diagnostic print private or send a complete message to the parent
fn print_line(text: &str) {
    if worker(|w| w.recovery_lines.as_mut().is_some_and(|lines| { lines.push(text.to_owned()); true })) {
        return;
    }
    if COLLECTING.load(Ordering::Acquire) && let Some(log) = PRINT_LOG.lock().unwrap().as_mut() {
        log.lines.push(text.to_owned());
        return;
    }
    // a closed pipe loses the line, as it would lose TLC's
    let _ = effect_io::RunnerPipe::frame(text).send();
}

impl RecoveryEffects {
    /// Operations of Init itself, excluding ASSUMEs and initial-state checks
    fn init(self) -> Vec<Effect> {
        INIT_EFFECTS.lock().unwrap_or_else(|e| e.into_inner()).iter().skip(self.seeds)
            .filter(|(fx, _)| fx & CHECK_EFFECT == 0).map(|(_, e)| e.clone()).collect()
    }

    pub(crate) fn active(self) -> bool {
        !self.through.is_empty() || !self.init().is_empty()
    }

    /// Continued violations have no worker walk. The deepest occurrence includes
    /// every recovery phase any shorter trace of this kind can reach
    pub(crate) fn active_for_repeated_check(self, depth: u64) -> bool {
        use warpspec_abi::trace_recovery::{ExpandedState, FinalActionRebuild, InvariantSite, StateSource, TraceFailure, recovery_requirements};
        let site = match depth {
            1 => InvariantSite::InitialState,
            2 => InvariantSite::Successor(ExpandedState::Initial),
            _ => InvariantSite::Successor(ExpandedState::Reached),
        };
        let walk = recovery_requirements(crate::check_order::CheckMode::Continue, TraceFailure::Invariant(site), Default::default());
        (walk.tlc_states() == StateSource::RecoveredFromFingerprint && self.active())
            || (walk.final_action() == FinalActionRebuild::RebuildFromParent && !self.through.is_empty())
    }

    pub(crate) fn recover_init(self) -> bool {
        if self.init_reads {
            // Init was evaluated against the ASSUME seeds, not its own final writes
            let seeds = INIT_EFFECTS.lock().unwrap_or_else(|e| e.into_inner()).iter()
                .take(self.seeds).filter_map(|(_, e)| match e {
                    Effect::Set(i, value) => Some((*i, *value)),
                    Effect::Print(_) => None,
                }).collect();
            if snapshot() != seeds { return false; }
        }
        for e in self.init() {
            start_effect(e);
        }
        true
    }

    pub(crate) fn recover_action(self, slot: u32, level: u64, run: impl FnOnce()) -> bool {
        let Some(&cut) = self.through.get(slot as usize) else { return false };
        struct Restore(ActionReplay, Mute);
        impl Drop for Restore {
            fn drop(&mut self) {
                worker(|w| w.cut = self.0);
                mute(self.1);
            }
        }
        let previous = worker(|w| std::mem::replace(&mut w.cut, ActionReplay::Through(cut)));
        let _restore = Restore(previous, mute(Mute::Off));
        expand_begin();
        at_level(level, run);
        !matches!(worker(|w| w.cut), ActionReplay::Unplaced)
    }
}

/// Commit the entire recovery together, never a partial pass or a diagnostic walk
pub(crate) fn recover<T>(run: impl FnOnce() -> Option<T>) -> Option<T> {
    let (verified, lines) = capture_recovery(run)?;
    for line in lines { print_line(&line); }
    Some(verified)
}

/// Keep the call-stack pass separate from the worker's earlier prints
pub(crate) fn capture_recovery<T>(run: impl FnOnce() -> Option<T>) -> Option<(T, Vec<String>)> {
    struct Recovery {
        before: Option<BTreeMap<i64, i64>>,
        outer_lines: Option<Vec<String>>,
        was: Mute,
    }
    impl Drop for Recovery {
        fn drop(&mut self) {
            worker(|w| w.recovery_lines = self.outer_lines.take());
            mute(self.was);
            if let Some(before) = &self.before { restore(before); }
        }
    }
    let mut recovery = Recovery {
        before: Some(snapshot()),
        outer_lines: worker(|w| w.recovery_lines.replace(Vec::new())),
        was: mute(Mute::Off),
    };
    let verified = run()?;
    let lines = worker(|w| w.recovery_lines.take()).expect("recovery captures prints");
    recovery.before = None;
    drop(recovery);
    Some((verified, lines))
}

/// The runtime as C function pointers, in the order of the model ABI's `ws_runtime`
#[repr(C)]
#[derive(Clone, Copy)]
pub struct Hooks {
    pub level: extern "C" fn() -> i64,
    pub reg_has: extern "C" fn(u64, i64) -> bool,
    pub reg_get: extern "C" fn(u64, i64) -> i64,
    pub reg_set: extern "C" fn(bool, u64, i64, i64) -> u64,
    pub pr_begin: extern "C" fn(bool, u64) -> u64,
    pub pr_text: extern "C" fn(u64, bool, u64, u32) -> u64,
    pub pr_int: extern "C" fn(u64, bool, i64) -> u64,
    pub pr_next: extern "C" fn(u64, bool) -> u64,
    pub pr_end: extern "C" fn(u64, bool) -> u64,
    pub expand_begin: extern "C" fn() -> u64,
}

mod c {
    pub extern "C" fn level() -> i64 {
        super::level()
    }
    pub extern "C" fn reg_has(fx: u64, i: i64) -> bool {
        super::reg_has(fx, i)
    }
    pub extern "C" fn reg_get(fx: u64, i: i64) -> i64 {
        super::reg_get(fx, i)
    }
    pub extern "C" fn reg_set(on: bool, fx: u64, i: i64, v: i64) -> u64 {
        super::reg_set(on, fx, i, v)
    }
    pub extern "C" fn pr_begin(on: bool, fx: u64) -> u64 {
        super::pr_begin(on, fx)
    }
    pub extern "C" fn pr_text(t: u64, on: bool, w: u64, n: u32) -> u64 {
        super::pr_text(t, on, w, n)
    }
    pub extern "C" fn pr_int(t: u64, on: bool, v: i64) -> u64 {
        super::pr_int(t, on, v)
    }
    pub extern "C" fn pr_next(t: u64, on: bool) -> u64 {
        super::pr_next(t, on)
    }
    pub extern "C" fn pr_end(t: u64, on: bool) -> u64 {
        super::pr_end(t, on)
    }
    pub extern "C" fn expand_begin() -> u64 {
        super::expand_begin()
    }
}

/// The runtime for code built outside the runner
pub static HOOKS: Hooks = Hooks {
    level: c::level,
    reg_has: c::reg_has,
    reg_get: c::reg_get,
    reg_set: c::reg_set,
    pr_begin: c::pr_begin,
    pr_text: c::pr_text,
    pr_int: c::pr_int,
    pr_next: c::pr_next,
    pr_end: c::pr_end,
    expand_begin: c::expand_begin,
};

/// Value text `v` as TLC prints it (`Values.ppr`): on one line when it fits in 80 columns,
/// else broken over lines by `tlc2.pprint.PrettyPrint.mypp`
pub fn ppr(v: &str) -> String {
    pprint::mypp(v, 80)
}

/// A port of TLC's `tlc2.pprint` (MIT License, Copyright (c) Microsoft Corporation), which
/// parses a value's text into a tree and formats it to a width
mod pprint {
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum K {
        Constant,
        Set,
        Sequence,
        Record,
        RecordPair,
        Function,
        FunctionPair,
        Subset,
    }

    struct Node {
        k: K,
        first: usize,
        last: usize,
        children: Vec<Node>,
    }

    impl Node {
        fn value(&self, s: &[char]) -> String {
            s[self.first..=self.last].iter().collect()
        }
        fn len(&self) -> usize {
            self.last + 1 - self.first
        }
    }

    /// `PrettyPrint.mypp`: `v` formatted to `width`, or `v` itself when it does not parse
    pub fn mypp(v: &str, width: usize) -> String {
        let s: Vec<char> = v.chars().collect();
        if s.is_empty() {
            return v.to_string();
        }
        let Some(tree) = parse(&s, 0) else {
            return v.to_string();
        };
        if tree.last + 1 != s.len() {
            return v.to_string();
        }
        format(&s, &tree, width as isize, 0, "")
    }

    fn at(s: &[char], i: usize) -> Option<char> {
        s.get(i).copied()
    }

    fn skip_ws(s: &[char], mut i: usize) -> Option<usize> {
        while at(s, i)?.is_whitespace() {
            i += 1;
        }
        Some(i)
    }

    fn starts(s: &[char], i: usize, p: &str) -> bool {
        let p: Vec<char> = p.chars().collect();
        s.len() >= i + p.len() && s[i..i + p.len()] == p[..]
    }

    fn parse(s: &[char], i: usize) -> Option<Node> {
        let i = skip_ws(s, i)?;
        match at(s, i)? {
            '{' => list(s, i, K::Set, 1, '}', ","),
            '<' => {
                if !starts(s, i, "<<") {
                    return None;
                }
                let mut n = list(s, i, K::Sequence, 2, '>', ",")?;
                if at(s, n.last + 1) != Some('>') {
                    return None;
                }
                n.last += 1;
                Some(n)
            }
            '[' => list(s, i, K::Record, 1, ']', ","),
            '(' => list(s, i, K::Function, 1, ')', "@@"),
            _ if starts(s, i, "SUBSET") => {
                let j = skip_ws(s, i + 6)?;
                let e = parse(s, j)?;
                Some(Node {
                    k: K::Subset,
                    first: i,
                    last: e.last,
                    children: vec![e],
                })
            }
            _ => constant(s, i),
        }
    }

    /// A set, sequence, record or function: `open` characters, then elements (or pairs)
    /// separated by `sep` up to `close`
    fn list(s: &[char], i: usize, k: K, open: usize, close: char, sep: &str) -> Option<Node> {
        let mut last = skip_ws(s, i + open)?;
        let mut children = Vec::new();
        while at(s, last)? != close {
            let e = match k {
                K::Record => pair(s, last, K::RecordPair, "|->")?,
                K::Function => pair(s, last, K::FunctionPair, ":>")?,
                _ => parse(s, last)?,
            };
            last = skip_ws(s, e.last + 1)?;
            if starts(s, last, sep) {
                last += sep.chars().count();
            }
            last = skip_ws(s, last)?;
            children.push(e);
        }
        Some(Node {
            k,
            first: i,
            last,
            children,
        })
    }

    fn pair(s: &[char], i: usize, k: K, div: &str) -> Option<Node> {
        let a = parse(s, i)?;
        let mut last = skip_ws(s, a.last + 1)?;
        if !starts(s, last, div) {
            return None;
        }
        last = skip_ws(s, last + div.chars().count())?;
        let b = parse(s, last)?;
        Some(Node {
            k,
            first: i,
            last: b.last,
            children: vec![a, b],
        })
    }

    fn constant(s: &[char], i: usize) -> Option<Node> {
        let first = skip_ws(s, i)?;
        let mut last = first;
        let node = |last| {
            Some(Node {
                k: K::Constant,
                first,
                last,
                children: Vec::new(),
            })
        };
        if at(s, first)? == '"' {
            loop {
                last += 1;
                if at(s, last)? == '"' {
                    break;
                }
            }
            return node(last);
        }
        if at(s, last)?.is_ascii_digit()
            && let Some(n) = interval(s, first)
        {
            return Some(n);
        }
        if at(s, last)? == '-' {
            last += 1;
            while at(s, last)?.is_ascii_digit() {
                last += 1;
                if last == s.len() {
                    break;
                }
            }
            return node(last - 1);
        }
        if at(s, last)?.is_alphanumeric() {
            while at(s, last)?.is_alphanumeric() {
                last += 1;
                if last == s.len() {
                    break;
                }
            }
            return node(last - 1);
        }
        None
    }

    fn interval(s: &[char], first: usize) -> Option<Node> {
        let mut last = first;
        if !at(s, last)?.is_ascii_digit() {
            return None;
        }
        while last < s.len() && s[last].is_ascii_digit() {
            last += 1;
        }
        if !starts(s, last, "..") {
            return None;
        }
        last += 2;
        if !at(s, last)?.is_ascii_digit() {
            return None;
        }
        while at(s, last)?.is_ascii_digit() {
            last += 1;
            if last == s.len() {
                break;
            }
        }
        Some(Node {
            k: K::Constant,
            first,
            last: last - 1,
            children: Vec::new(),
        })
    }

    fn format(s: &[char], v: &Node, width: isize, trailer: isize, pad: &str) -> String {
        if v.len() as isize <= width - trailer {
            return v.value(s);
        }
        match v.k {
            K::Constant | K::RecordPair | K::FunctionPair => v.value(s),
            K::Set => simple(s, v, width, trailer, pad, "{ ", " }", "  ", ","),
            K::Sequence => simple(s, v, width, trailer, pad, "<< ", " >>", "   ", ","),
            K::Subset => simple(s, v, width, trailer, pad, "SUBSET ", " ", " ", ","),
            K::Function => pairs(s, v, width, trailer, pad, ("( ", " )", "  ", " @@", " :>", "    ")),
            K::Record => pairs(s, v, width, trailer, pad, ("[ ", " ]", "  ", ",", " |->", "    ")),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn simple(
        s: &[char],
        v: &Node,
        width: isize,
        trailer: isize,
        pad: &str,
        open: &str,
        close: &str,
        ipad: &str,
        sep: &str,
    ) -> String {
        let width = width - open.len().max(ipad.len()) as isize;
        let trailer = trailer + close.len() as isize;
        let pad = format!("{pad}{ipad}");
        let mut o = String::from(open);
        let n = v.children.len();
        for (i, c) in v.children.iter().enumerate() {
            if i + 1 < n {
                o += &format(s, c, width, sep.len() as isize, &pad);
                o += sep;
                o.push('\n');
                o += &pad;
            } else {
                o += &format(s, c, width, trailer, &pad);
            }
        }
        o + close
    }

    fn pairs(
        s: &[char],
        v: &Node,
        width: isize,
        trailer: isize,
        pad: &str,
        (open, close, ipad, sep, div, divpad): (&str, &str, &str, &str, &str, &str),
    ) -> String {
        let width = width - open.len().max(ipad.len()) as isize;
        let trailer = trailer + close.len() as isize;
        let pad = format!("{pad}{ipad}");
        let dp = format!("{pad}{divpad}");
        let (sepl, divl, dpl) = (sep.len() as isize, div.len() as isize, divpad.len() as isize);
        let mut o = String::from(open);
        let n = v.children.len();
        for (i, p) in v.children.iter().enumerate() {
            let (a, b) = (&p.children[0], &p.children[1]);
            let (al, bl) = (a.len() as isize, b.len() as isize);
            if i + 1 < n {
                if al + divl + 1 + bl + sepl <= width {
                    o += &format!("{}{div} {}{sep}\n{pad}", a.value(s), b.value(s));
                } else if al + divl <= width {
                    o += &format!(
                        "{}{div}\n{dp}{}{sep}\n{pad}",
                        a.value(s),
                        format(s, b, width - dpl, sepl, &dp)
                    );
                } else {
                    o += &format!(
                        "{}{div}\n{dp}{}{sep}\n{pad}",
                        format(s, a, width, trailer + divl, &pad),
                        format(s, b, width - dpl, sepl, &dp)
                    );
                }
            } else if al + divl + 1 + bl <= width - trailer {
                o += &format!("{}{div} {}", a.value(s), b.value(s));
            } else if al + divl <= width {
                o += &format!(
                    "{}{div}\n{dp}{}",
                    a.value(s),
                    format(s, b, width - dpl, trailer, &dp)
                );
            } else {
                o += &format!(
                    "{}{div}\n{dp}{}",
                    format(s, a, width, trailer + divl, &pad),
                    format(s, b, width - dpl, trailer, &dp)
                );
            }
        }
        o + close
    }
}

/// The lock the crate's tests take to run the checker's process-wide runtime
#[cfg(test)]
pub(crate) mod test_support {
    use std::sync::{Mutex, MutexGuard, PoisonError};

    /// Held by every test that runs the runtime: its registers, Init's pending effects, the
    /// print log, muting and the halt are shared by every thread, so a search, a trace
    /// rebuild or the runtime's own tests running beside another would see its effects
    static RT_TEST_LOCK: Mutex<()> = Mutex::new(());

    /// Holds the runtime for the calling test until the guard drops, starting it as a new
    /// process has it, whatever a test that panicked holding it left behind
    pub(crate) fn runtime_alone() -> MutexGuard<'static, ()> {
        let guard = RT_TEST_LOCK.lock().unwrap_or_else(PoisonError::into_inner);
        super::begin();
        super::set_level(0);
        guard
    }
}

#[cfg(test)]
mod tests {
    use super::test_support::runtime_alone;
    use super::*;

    #[test]
    fn runtime_io_only_uses_the_permit_boundary() {
        let file = include_str!("rt.rs").replace("\r\n", "\n");
        let (source, _) = file.rsplit_once("\n#[cfg(test)]\nmod tests {").unwrap();
        let compact: String = source.lines()
            .filter(|line| !line.trim_start().starts_with("//"))
            .flat_map(str::split_whitespace).collect();
        for direct in ["std::fs", "fs::write", "OpenOptions", "File::create", "std::process",
                       "Command::new", "SystemTime::now", "Instant::now", "std::io",
                       "stdout", ".write_all(", "println!", "print!", "writeln!", "write!"] {
            assert!(!compact.contains(direct), "direct runtime operation: {direct}");
        }
        assert_eq!(compact.matches("effect_io::RunnerPipe::frame(text).send(").count(), 1);
    }

    #[test]
    fn checks_read_each_slot_once_and_replay_without_effects() {
        let _runtime = runtime_alone();
        begin();
        set_level(3);
        reg_set(true, 0, 1, 4);
        let mut draws = [2, 9, 6].into_iter();
        set_draw_source(move |_| draws.next().unwrap_or(u32::MAX));
        let run = || {
            expand_begin();
            let before = reg_get(1, 1);
            let first = draw(2, 10);
            reg_set(true, 3, 1, 5);
            let token = pr_begin(true, 4);
            let token = pr_int(token, true, before);
            let token = pr_next(token, true);
            let token = pr_int(token, true, reg_get(5, 1));
            pr_end(token, true);
            assert_eq!(reg_get(1, 1), before);
            assert_eq!(draw(2, 10), first);
            // an unnumbered read sees this expansion's write, afresh each time
            (before, first, reg_get(0, 1))
        };
        let (result, log) = PrintLog::collect(true, || {
            let result = run();
            let saved = ExpansionReads::current();
            reg_set(true, 0, 1, 77);
            let n = effects();
            assert_eq!(saved.replay(run), Some(result));
            // a site that reads another register, draws from a set of another size (an empty
            // one included), consumes another kind of input or saved none diverges
            assert_eq!(saved.replay(|| reg_get(1, 2)), None);
            assert_eq!(saved.replay(|| draw(2, 11)), None);
            assert_eq!(saved.replay(|| draw(2, 0)), None);
            assert_eq!(saved.replay(|| draw(1, 10)), None);
            assert_eq!(saved.replay(|| reg_get(2, 1)), None);
            assert_eq!(saved.replay(|| draw(7, 0)), Some(u32::MAX));
            // no unnumbered draw is saved, so a rebuild cannot make one
            assert_eq!(saved.replay(|| draw(0, 10)), None);
            // each numbered site sees what it saw, whichever slots the rebuild walks first
            assert_eq!(saved.replay(|| (reg_get(5, 1), draw(2, 10), reg_get(1, 1))), Some((5, 2, 4)));
            // a rebuild inside a recovery's action cut still does every write of the expansion
            let cut = worker(|w| std::mem::replace(&mut w.cut, ActionReplay::Through(0)));
            assert_eq!(saved.replay(run), Some(result));
            worker(|w| w.cut = cut);
            assert_eq!(effects(), n);
            assert_eq!(reg_get(0, 1), 77);
            assert_eq!(draw(0, 10), 9);
            result
        });
        assert_eq!(result, (4, 2, 5));
        assert_eq!(log.into_lines(), ["4  5"]);
        begin();
        assert_eq!(draw(1, 10), u32::MAX);
    }

    #[test]
    fn unnumbered_reads_between_slots_are_not_saved() {
        let _runtime = runtime_alone();
        begin();
        set_thread_level(None);
        set_level(2);
        reg_set(true, 0, 1, 4);
        // slot 1, an invariant checked inline, then slot 2, as `successors` runs them
        let search = |inline: bool| {
            expand_begin();
            let a = reg_get(1, 1);
            let checked = inline.then(|| reg_get(0, 1));
            let b = reg_get(2, 1);
            (a, checked, b)
        };
        assert_eq!(search(true), (4, Some(4), 4));
        let saved = ExpansionReads::current();
        assert_eq!(saved.reads, [
            Observation::Register { fx: 1, key: 1, value: Some(4) },
            Observation::Register { fx: 2, key: 1, value: Some(4) },
        ]);
        // a pruned successor's walk that skips the inline check reads what the search did
        search(false);
        assert_eq!(ExpansionReads::current(), saved);
        // a kept state's build walks slot 2 alone
        assert_eq!(saved.replay(|| reg_get(2, 1)), Some(4));
        assert_eq!(saved.replay(|| search(false)), Some((4, None, 4)));
        // the inline check read the live registers, which no rebuild sees
        assert_eq!(saved.replay(|| search(true)), None);
        // invariant checks outside any expansion leave nothing behind
        expand_begin();
        set_draw_source(|_| 1);
        for _ in 0..1000 {
            assert_eq!(reg_get(0, 1), 4);
            assert_eq!(draw(0, 10), 1);
        }
        assert!(ExpansionReads::current().reads.is_empty());
    }

    #[test]
    fn rebuilds_read_only_saved_inputs_and_their_own_writes() {
        let _runtime = runtime_alone();
        begin();
        set_thread_level(None);
        reg_set(true, 0, 1, 4);
        expand_begin();
        assert_eq!(reg_get(1, 1), 4);
        let saved = ExpansionReads::current();
        // a later state writes the register live after the expansion was saved
        reg_set(true, 0, 1, 77);
        assert_eq!(saved.replay(|| reg_get(1, 1)), Some(4));
        for unnumbered in [|| reg_get(0, 1), || i64::from(reg_has(0, 1))] {
            assert_eq!(saved.replay(unnumbered), None);
        }
        // the search drew nothing unnumbered from an empty set either
        assert_eq!(saved.replay(|| draw(0, 0)), None);
        // what the rebuild wrote itself it reads back, and the live register stays
        assert_eq!(saved.replay(|| { reg_set(true, 0, 1, 5); reg_get(0, 1) }), Some(5));
        assert_eq!(reg_get(0, 1), 77);
    }

    #[test]
    fn rebuilds_leave_other_workers_and_the_shared_halt_alone() {
        let _runtime = runtime_alone();
        fn start() {
            reg_set(true, 1, 3, 9);
            let token = pr_begin(true, 2);
            let token = pr_int(token, true, 7);
            pr_end(token, true);
        }
        let pending = || PENDING.lock().unwrap().clone();
        begin();
        set_thread_level(None);
        record_start(start);
        let init = pending();
        assert_eq!(init, [(1, Effect::Set(3, 9)), (2, Effect::Print("7".into()))]);
        expand_begin();
        let saved = ExpansionReads::current();
        // `inside` runs on another worker while this one rebuilds, which does Init's effects
        // muted and halts itself
        let beside = |inside: fn() -> bool| {
            let barrier = std::sync::Barrier::new(2);
            std::thread::scope(|scope| {
                let other = scope.spawn(|| {
                    barrier.wait();
                    let seen = inside();
                    barrier.wait();
                    seen
                });
                let rebuilt = saved.replay(|| {
                    barrier.wait();
                    barrier.wait();
                    start_rest();
                    let regs = snapshot();
                    halt();
                    (regs, halted())
                });
                (rebuilt, other.join().unwrap())
            })
        };
        let ((rebuilt, seen), log) = PrintLog::collect(true, || beside(|| {
            let token = pr_begin(true, 0);
            let token = pr_int(token, true, 1);
            pr_end(token, true);
            halted()
        }));
        assert_eq!(rebuilt, Some((BTreeMap::from([(3, 9)]), true)));
        // the other worker printed and was never halted; Init's effects are still to do
        assert!(!seen);
        assert_eq!(log.into_lines(), ["1"]);
        assert!(!halted());
        assert_eq!(pending(), init);
        assert_eq!(snapshot(), BTreeMap::new());
        // a halted search stays halted for every worker through a rebuild
        halt();
        let ((rebuilt, seen), log) = PrintLog::collect(true, || beside(halted));
        assert_eq!(rebuilt, Some((BTreeMap::from([(3, 9)]), true)));
        assert!(seen);
        assert!(log.into_lines().is_empty());
        assert!(halted());
        assert_eq!(pending(), init);
        assert_eq!(snapshot(), BTreeMap::new());
        begin();
    }

    #[test]
    fn a_check_that_panics_again_puts_every_worker_s_mute_back() {
        let _runtime = runtime_alone();
        set_thread_level(None);
        let quiet = std::panic::catch_unwind(|| again(|| -> () { panic!("a failing check") }));
        assert!(quiet.is_err());
        assert_eq!(muted(), Mute::Off);
        // the search prints again once the check unwound
        let ((), log) = PrintLog::collect(true, || {
            let token = pr_begin(true, 0);
            let token = pr_int(token, true, 4);
            pr_end(token, true);
        });
        assert_eq!(log.into_lines(), ["4"]);
        // a worker the check spread over halted every worker before the panic, which stays
        let halting = std::panic::catch_unwind(|| again(|| -> () {
            mute_all(Mute::All);
            panic!("a failing check")
        }));
        assert!(halting.is_err());
        assert!(halted());
        begin();
    }

    #[test]
    fn a_replay_from_init_writes_init_s_registers_again_on_its_own_thread() {
        let _runtime = runtime_alone();
        // startup sets register 2, then Init sets register 1 as it generates each state
        fn start() {
            reg_set(true, 1, 2, 7);
            reg_set(true, 2, 1, 1);
            reg_set(true, 3, 1, 2);
        }
        set_init_in_order(true);
        record_start(start);
        assert!(init_writes(1));
        assert!(!init_writes(3));
        start_rest();
        started();
        let after_init = BTreeMap::from([(1, 2), (2, 7)]);
        assert_eq!(snapshot(), after_init);
        let seen = rehearse(|| {
            replay_from_init();
            let before = snapshot();
            start_through(EffectCut::through(2));
            let first = (snapshot(), reg_get(0, 1));
            start_rest();
            (before, first, reg_get(0, 1))
        });
        // the first initial state's checks read Init's first write, the levels after its last
        assert_eq!(seen, (BTreeMap::new(), (BTreeMap::from([(1, 1), (2, 7)]), 1), 2));
        // the search's registers and Init's effects yet to do are as the search left them
        assert_eq!(snapshot(), after_init);
        assert!(pending(|p| p.is_empty()));
        reg_set(true, 0, 1, 99);
        rehearse(|| {
            replay_from_init();
            start_rest();
            started();
        });
        assert_eq!(reg_get(0, 1), 99);
        replay_from_start();
        assert_eq!(snapshot(), after_init);
        begin();
    }

    #[test]
    fn start_prints_reads_init_prints_without_doing_them() {
        let _runtime = runtime_alone();
        fn writes() {
            reg_set(true, 1, 3, 9);
        }
        fn prints() {
            writes();
            let token = pr_begin(true, 2);
            pr_end(token, true);
        }
        begin();
        let (found, log) = PrintLog::collect(true, || (start_prints(writes), start_prints(prints)));
        assert_eq!(found, (false, true));
        // nothing printed, set or kept for the search to do
        assert!(log.into_lines().is_empty());
        assert_eq!(snapshot(), BTreeMap::new());
        assert!(PENDING.lock().unwrap().is_empty() && !init_prints());
    }

    #[test]
    fn worker_hooks_keep_expansions_and_prints_separate() {
        let _runtime = runtime_alone();
        let barrier = std::sync::Barrier::new(2);
        std::thread::scope(|scope| {
            for depth in [5, 8] {
                let barrier = &barrier;
                scope.spawn(move || {
                    set_thread_level(Some(depth));
                    expand_begin();
                    let first = fresh(7);
                    let effects = collect_start(|| {
                        reg_set(true, 1, 3, depth as i64);
                        let token = pr_begin(true, 2);
                        let token = pr_int(token, true, level());
                        barrier.wait();
                        pr_end(token, true);
                        assert_eq!(level(), depth as i64);
                        assert!(first && !fresh(7));
                        assert_eq!(reg_get(4, 3), depth as i64);
                        assert_eq!(ExpansionReads::current().reads, [Observation::Register {
                            fx: 4, key: 3, value: Some(depth as i64),
                        }]);
                    });
                    assert!(!recording());
                    assert_eq!(effects, [(1, Effect::Set(3, depth as i64)), (2, Effect::Print(depth.to_string()))]);
                });
            }
        });
    }

    #[test]
    fn runner_pipe_frames_one_complete_print() {
        let message = effect_io::RunnerPipe::frame("42\n43");
        assert_eq!(message.as_bytes(), b"print: 42\nprint: 43\n");
    }

    #[test]
    fn nested_recovery_restores_the_outer_capture_on_success_and_failure() {
        let _runtime = runtime_alone();
        let (inner, outer) = capture_recovery(|| {
            print_line("before");
            let (_, inner) = capture_recovery(|| {
                print_line("inner");
                Some(())
            })?;
            print_line("between");
            let rejected = capture_recovery::<()>(|| {
                print_line("discarded");
                None
            });
            assert_eq!(rejected, None);
            print_line("after");
            Some(inner)
        }).unwrap();
        assert_eq!(inner, ["inner"]);
        assert_eq!(outer, ["before", "between", "after"]);
        assert!(worker(|w| w.recovery_lines.is_none()));
    }

    #[test]
    fn pretty_print_only_formats_complete_sequences() {
        for input in ["<function>", "<filter>", "<<>", "<<1>", "{<function>}", "{<<1>}", "<x1>>", "<<1>x"] {
            assert_eq!(ppr(input), input);
            assert_eq!(pprint::mypp(input, 4), input);
        }
        assert_eq!(ppr("<<1, 2>>"), "<<1, 2>>");
        assert_eq!(pprint::mypp("<<1, 2>>", 4), "<< 1,\n   2 >>");
    }

    #[test]
    fn short_values_print_as_they_are() {
        assert_eq!(ppr("<<1, \"a\">>"), "<<1, \"a\">>");
        assert_eq!(ppr("[a |-> 1, b |-> {}]"), "[a |-> 1, b |-> {}]");
        // text that does not parse prints as it is
        assert_eq!(ppr("a_b"), "a_b");
    }

    #[test]
    fn long_values_wrap_at_80_columns_as_tlc_wraps_them() {
        let xs: Vec<String> = (1..=30).map(|i| (i * 1000).to_string()).collect();
        let v = format!("<<{}>>", xs.join(", "));
        let want: Vec<String> = xs
            .iter()
            .enumerate()
            .map(|(i, x)| {
                let lead = if i == 0 { "<< " } else { "   " };
                let tail = if i + 1 == xs.len() { " >>" } else { "," };
                format!("{lead}{x}{tail}")
            })
            .collect();
        assert_eq!(ppr(&v), want.join("\n"));
        let r = format!("[a |-> {v}, b |-> 2]");
        let got = ppr(&r);
        assert!(got.starts_with("[ a |->\n      << 1000,\n         2000,"), "{got}");
        assert!(got.ends_with(" >>,\n  b |-> 2 ]"), "{got}");
    }

    #[test]
    fn a_shared_effect_happens_once_per_expansion() {
        let _runtime = runtime_alone();
        expand_begin();
        assert!(fresh(7));
        assert!(!fresh(7));
        assert!(fresh(0) && fresh(0));
        expand_begin();
        assert!(fresh(7));
    }
}
