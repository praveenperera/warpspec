//! Runs a decoded library's callbacks as the code of a compiled model

use std::any::Any;
use std::cell::Cell;
use std::ffi::c_void;
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use std::sync::{Arc, OnceLock};
use std::sync::atomic::{AtomicBool, AtomicPtr, Ordering};

use color_eyre::eyre::{Result, bail, ensure, eyre};

use super::decode::text;
use super::table::{EmitBuild, EmitPruned, EmitSuccessor, EmitTraced, StrRef, SuccessorBatch, ValueVisitor, WriteBytes};
use crate::compiled::{CompiledCode, Entry, LiveEntry, ModelArena, SuccessorChunk, ValueWriter};
use crate::generated::{ArenaUnanswered, BuildOutcome, Fault, NextOverflow, OrderedBuild, OrderedWalk, OverflowAction, Stage};
use crate::rt::{Mute, mute};
use crate::trace;
use warpspec_abi::fault::NextFault;
use warpspec_abi::{
    FAULT_OVERFLOW, INV_EVAL_ERROR, INV_OVERFLOW, KIND_FUN, KIND_REC, KIND_SEQ, KIND_SET, NO_SITE, NO_SLOT, PRUNED_TRUNCATED,
    SiteRef, StepEvent, classify_site,
};

type Ctx = *mut c_void;
type SuccessorsFn = unsafe extern "C" fn(Ctx, *const u64, EmitSuccessor, *mut c_void) -> u32;
type BatchFn = unsafe extern "C" fn(Ctx, *const u64, *mut SuccessorBatch) -> u32;
type TracedFn = unsafe extern "C" fn(Ctx, *const u64, EmitTraced, *mut c_void) -> u32;
pub(super) type OrderedFn = unsafe extern "C" fn(Ctx, *const u64, EmitBuild, *mut c_void) -> u32;
type StateCodeFn = unsafe extern "C" fn(Ctx, *const u64) -> u32;
type InvariantFn = unsafe extern "C" fn(Ctx, *const u64, u32) -> u32;
type DecodeFn = unsafe extern "C" fn(Ctx, *const u64, usize, *const ValueVisitor, *mut c_void) -> u32;
type HashFn = unsafe extern "C" fn(Ctx, *const u64) -> u64;
type CanonicalizeFn = unsafe extern "C" fn(Ctx, *const u64, *mut u64) -> u32;
type LiveStateFn = unsafe extern "C" fn(Ctx, *const u64, bool, *mut u64) -> u32;
type LiveStepFn = unsafe extern "C" fn(Ctx, *const u64, *const u64, bool, *mut u64) -> u32;
type LiveTableauFn = unsafe extern "C" fn(Ctx, *const u64, *mut u64) -> u32;
type StepCodeFn = unsafe extern "C" fn(Ctx, *const u64, *const u64) -> u32;
type NextFaultFn = unsafe extern "C" fn(Ctx, *const u64, *mut u32) -> u32;
type TracedPrunedFn = unsafe extern "C" fn(Ctx, *const u64, EmitPruned, *mut c_void) -> u32;
type DecodePrunedFn = unsafe extern "C" fn(Ctx, *const u64, u32, *const u64, usize, usize, *const ValueVisitor, *mut c_void) -> u32;
type DecodeInitPrunedFn = unsafe extern "C" fn(Ctx, usize, usize, *const ValueVisitor, *mut c_void) -> u32;
type WriteFn = unsafe extern "C" fn(Ctx, WriteBytes, *mut c_void) -> u32;
type InstallFn = unsafe extern "C" fn(Ctx, *const u8, usize) -> u32;
type StartFn = unsafe extern "C" fn(Ctx);

/// What the runner fingerprints of a state
#[derive(Clone, Copy)]
pub(super) enum Key {
    /// The model's own hashes, `hi` absent where it has one alone
    Model { lo: HashFn, hi: Option<HashFn> },
    /// A hash of the words the model writes for the state's orbit
    Canonical(CanonicalizeFn),
    /// A hash of the state's words
    Words,
}

#[derive(Clone, Copy)]
pub(super) struct LiveFns {
    pub(super) state: LiveStateFn,
    pub(super) step: LiveStepFn,
    pub(super) tableau: Option<LiveTableauFn>,
}

/// What the model tells of a check that failed, each part where it can
#[derive(Clone, Copy)]
pub(super) struct Faults {
    /// The bits its `FAULT_*` codes give a meaning
    pub(super) bits: u32,
    /// Whether the site alone tells a failed VIEW from an error of Next
    pub(super) names_view_by_site: bool,
    pub(super) slot: Option<StateCodeFn>,
    pub(super) code: Option<StateCodeFn>,
    pub(super) site: Option<HashFn>,
    pub(super) next: Option<NextFaultFn>,
    pub(super) action: Option<StepCodeFn>,
    pub(super) decode: Option<DecodeFn>,
}

#[derive(Clone, Copy)]
pub(super) struct PrunedFns {
    pub(super) traced: TracedPrunedFn,
    pub(super) decode: DecodePrunedFn,
    pub(super) decode_init: DecodeInitPrunedFn,
}

/// The interned-value arena the model's states hold handles into
pub(super) struct Arena {
    pub(super) export: WriteFn,
    pub(super) install: InstallFn,
    pub(super) answers: ArenaAnswers,
}

/// Whether the model says which operations its arena left unanswered. Its code raises such an
/// operation as an error, so where it does not say, an error it raised may not be TLC's
pub(super) enum ArenaAnswers {
    Told(WriteFn),
    Untold { raised: AtomicBool },
}

/// What a run needed of its library that the table does not say
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Unproven {
    /// Where a build that failed comes among the successors
    Failure,
    /// Which successor a pruned one's failure belongs to
    PrunedFailure,
}

impl std::fmt::Display for Unproven {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Self::Failure => {
                "computing a successor failed, and a library of a model ABI version before 3 does not say which of the state's successors come before it, so nothing tells the failure TLC meets first"
            }
            Self::PrunedFailure => {
                "the library reports a pruned successor's failure away from the successor, so nothing tells which checks TLC makes before it"
            }
        })
    }
}

/// The callbacks of an open library
pub(super) struct LibraryCode {
    pub(super) ctx: Ctx,
    pub(super) name: String,
    pub(super) words: usize,
    pub(super) successors: SuccessorsFn,
    pub(super) batch: Option<BatchFn>,
    /// Whether the runner acts on each successor as the model emits it: a model that calls the
    /// checker's runtime, whose prints and register reads depend on that order
    pub(super) reenters: bool,
    pub(super) traced: TracedFn,
    /// The walk that names each build's slot, in a model that tells its actions apart
    pub(super) ordered: Option<OrderedFn>,
    pub(super) invariants: StateCodeFn,
    pub(super) invariant_failed: Option<InvariantFn>,
    pub(super) decode: DecodeFn,
    pub(super) key: Key,
    pub(super) live: Option<LiveFns>,
    pub(super) faults: Faults,
    pub(super) start: Option<StartFn>,
    pub(super) pruned: Option<PrunedFns>,
    pub(super) arena: Option<Arena>,
    /// Whether `successors` reports its first failure where Next meets it
    pub(super) places_failures: bool,
    /// Why nothing proves the run's answer, once it has met such a case
    pub(super) unproven: OnceLock<Unproven>,
    /// Keeps the callbacks mapped
    pub(super) _lib: Option<libloading::Library>,
}

// SAFETY: the ABI lets every callback run on many threads at once with the same `ctx`
unsafe impl Send for LibraryCode {}
// SAFETY: as above
unsafe impl Sync for LibraryCode {}

/// The library whose callbacks the entry points below reach. A session holds one at a time
static ACTIVE: AtomicPtr<LibraryCode> = AtomicPtr::new(std::ptr::null_mut());

#[inline]
fn active() -> &'static LibraryCode {
    // SAFETY: the entry points run only while the session that activated the code holds it
    unsafe { &*ACTIVE.load(Ordering::Acquire) }
}

impl Drop for LibraryCode {
    fn drop(&mut self) {
        let _ = ACTIVE.compare_exchange(std::ptr::from_mut(self), std::ptr::null_mut(), Ordering::AcqRel, Ordering::Acquire);
    }
}

/// `len` items at `ptr`, which may be null only when `len` is 0
///
/// # Safety
/// A non-null `ptr` must point at `len` readable items
pub(super) unsafe fn items<'a, T>(ptr: *const T, len: usize, what: &str) -> Result<&'a [T]> {
    if len == 0 {
        return Ok(&[]);
    }
    ensure!(!ptr.is_null(), "{what}: null pointer for {len} entries");
    ensure!(ptr.is_aligned(), "{what}: misaligned pointer");
    // from_raw_parts requires the slice to span at most isize::MAX bytes
    ensure!(len.checked_mul(size_of::<T>()).is_some_and(|b| b <= isize::MAX as usize), "{what}: {len} entries exceed the largest slice");
    // SAFETY: the caller's contract
    Ok(unsafe { std::slice::from_raw_parts(ptr, len) })
}

/// Why `state` cannot be read as a state, if it cannot
pub(super) fn bad_state(state: *const u64) -> Option<&'static str> {
    if state.is_null() {
        Some("a null state")
    } else if !state.is_aligned() {
        Some("a misaligned state")
    } else {
        None
    }
}

impl LibraryCode {
    /// Makes `code` the library the entry points reach, until it is dropped
    pub(super) fn activate(code: Self) -> Arc<Self> {
        let code = Arc::new(code);
        ACTIVE.store(Arc::as_ptr(&code).cast_mut(), Ordering::Release);
        code
    }

    /// Notes that the model raised an error
    pub(super) fn raised(&self) {
        if let Some(Arena { answers: ArenaAnswers::Untold { raised }, .. }) = &self.arena {
            raised.store(true, Ordering::Relaxed);
        }
    }

    /// Notes that computing a successor failed
    fn failed(&self) {
        self.raised();
        if !self.places_failures {
            self.unproven.get_or_init(|| Unproven::Failure);
        }
    }

    /// `code`, of an invariant or a pruned state's check, noted where it is an error
    #[inline]
    fn checked(&self, code: u32) -> u32 {
        if code & (INV_EVAL_ERROR | INV_OVERFLOW) != 0 {
            self.raised();
        }
        code
    }

    /// The answer `atom` of a liveness callback, noted where an atom raised an error
    #[inline]
    fn tested(&self, atom: u32) -> u32 {
        if atom != 0 {
            self.raised();
        }
        atom
    }

    /// Stops the run on a library that broke the ABI's contract
    fn broke(&self, what: impl std::fmt::Display) -> ! {
        panic!("model library {}: {what}", self.name)
    }

    fn succeeded(&self, callback: &str, status: u32) {
        if status != 0 {
            self.broke(format_args!("{callback} failed with status {status}"));
        }
    }

    /// The words the model writes for `s`'s orbit, hashed; 0, which no state's hash is, when it
    /// fails
    ///
    /// # Safety
    /// `s` must point at a state of the model
    unsafe fn canonical(&self, canonicalize: CanonicalizeFn, s: *const u64, hash: fn(&[u64]) -> u64) -> u64 {
        let run = |out: &mut [u64]| {
            // SAFETY: the ABI's canonicalize contract; `out` holds a state
            if unsafe { canonicalize(self.ctx, s, out.as_mut_ptr()) } == 0 { hash(out) } else { 0 }
        };
        if self.words <= 16 { run(&mut [0; 16][..self.words]) } else { run(&mut [0; warpspec_abi::MAX_WORDS][..self.words]) }
    }

    /// Delivers the events of `successors` from inside the model's call
    fn stream(&self, s: &[u64], deliver: &mut dyn FnMut(SuccessorChunk<'_>)) {
        struct Streamed<'a> {
            deliver: &'a mut dyn FnMut(SuccessorChunk<'_>),
            words: usize,
            bad: Option<String>,
            /// A panic of the runner's code, resumed once the model returns
            panic: Option<Box<dyn Any + Send>>,
        }
        unsafe extern "C" fn emit(user: *mut c_void, kind: u32, state: *const u64) {
            // SAFETY: `user` is the `Streamed` below
            let e = unsafe { &mut *user.cast::<Streamed<'_>>() };
            if e.panic.is_some() || e.bad.is_some() {
                return;
            }
            // SAFETY: the ABI's emit contract
            match unsafe { event(kind, state, e.words) } {
                Ok(chunk) => e.panic = catch_unwind(AssertUnwindSafe(|| (e.deliver)(chunk))).err(),
                Err(why) => e.bad = Some(why),
            }
        }
        let mut e = Streamed { deliver, words: self.words, bad: None, panic: None };
        // SAFETY: the ABI's successors contract; `e` outlives the call
        let status = unsafe { (self.successors)(self.ctx, s.as_ptr(), emit, (&raw mut e).cast()) };
        if let Some(p) = e.panic {
            resume_unwind(p);
        }
        self.succeeded("successors", status);
        if let Some(why) = e.bad {
            self.broke(why);
        }
    }

    /// The events of one state, recorded so that no runner code runs inside the model's frames
    fn record(&self, s: &[u64], batch: Option<BatchFn>) -> Events {
        let mut e = Events::take(self.words);
        if let Some(batch) = batch {
            let mut out = SuccessorBatch::EMPTY;
            // SAFETY: the ABI's successors_batch contract; `out` outlives the call
            let status = unsafe { batch(self.ctx, s.as_ptr(), &mut out) };
            self.succeeded("successors_batch", status);
            // SAFETY: the ABI's successors_batch contract, and nothing has called the model on
            // this thread since
            unsafe { e.push_batch(&out) };
        } else {
            // SAFETY: the ABI's successors contract; `e` outlives the call
            let status = unsafe { (self.successors)(self.ctx, s.as_ptr(), record_event, (&raw mut e).cast()) };
            self.succeeded("successors", status);
        }
        if let Some(why) = e.bad.take() {
            self.broke(why);
        }
        e
    }

    /// Whether a state's successors include one that failed in Next, its constraints or its
    /// fingerprint, or a pruned one whose sequence its slot cut short
    fn fails(&self, s: &[u64]) -> bool {
        let mut failed = false;
        self.successors(s, &mut |chunk| match chunk {
            SuccessorChunk::Overflow | SuccessorChunk::Pruned(PRUNED_TRUNCATED) => failed = true,
            SuccessorChunk::Kept(_) | SuccessorChunk::Constrained | SuccessorChunk::Pruned(_) => {}
        });
        failed
    }

    /// The `FAULT_*` code of the check that stopped the first build to fail from `s`, 0 where
    /// the model cannot tell
    fn fault_code(&self, s: &[u64]) -> u32 {
        // SAFETY: the ABI's overflow_fault contract
        self.faults.code.map_or(0, |f| unsafe { f(self.ctx, s.as_ptr()) }) & self.faults.bits
    }

    /// The site that check left, where the model names one
    fn fault_site(&self, s: &[u64]) -> Option<u64> {
        // SAFETY: the ABI's overflow_site contract
        self.faults.site.and_then(|f| unsafe { f(self.ctx, s.as_ptr()) }.checked_sub(1))
    }

    /// How the ordered walk reports the first build to fail from `s`: a code and site a search
    /// admits as evidence, which names the class of an error only where the model proves it.
    /// [`CompiledCode::first_failure`] gives the run's report what the model says itself
    fn failed_build(&self, s: &[u64]) -> BuildOutcome {
        let code = match self.fault_code(s) {
            0 => FAULT_OVERFLOW,
            code => code & !warpspec_abi::FAULT_UNKNOWN,
        };
        let raised = Fault::from_code(code).is_some_and(|f| f != Fault::Overflow);
        let site = match self.fault_site(s).map(classify_site) {
            Some(SiteRef::Table(site)) => site,
            Some(
                SiteRef::EvalError | SiteRef::Generated | SiteRef::Composed | SiteRef::Incomplete | SiteRef::Fork | SiteRef::Truncated | SiteRef::None,
            )
            | None => {
                if raised { 0 } else { NO_SITE }
            }
        };
        BuildOutcome::Failed { fault: code, site }
    }

    /// The builds of `s` as `successors` tells them, which names no slot: each event is a build
    /// of one copy at its place among them. TLC stops at the first build that fails, and so
    /// does this walk
    fn unnamed_builds(&self, s: &[u64], visit: &mut dyn FnMut(OrderedBuild<'_, [u64]>) -> bool) -> OrderedWalk {
        let blank = vec![0; self.words];
        let mut walk = Unnamed { visit, blank: &blank, built: 0, held: false, code: 0, failed: false, done: false };
        let mut astray = false;
        if self.reenters {
            let mut was = None;
            // the effects of what follows a candidate happen after its check, so its failure
            // can only be the next event
            let mut beside = false;
            self.stream(s, &mut |chunk| {
                astray |= matches!(chunk, SuccessorChunk::Pruned(_)) && !beside;
                beside = matches!(chunk, SuccessorChunk::Constrained);
                if walk.ended() {
                    return;
                }
                walk.event(chunk);
                // the model goes on to its last successor, and a stopped walk takes no effect
                // of what follows
                if walk.ended() {
                    was = Some(mute(Mute::All));
                }
            });
            if let Some(was) = was {
                mute(was);
            }
        } else {
            let e = self.record(s, None);
            astray = !e.in_order(&mut |chunk| {
                if !walk.ended() {
                    walk.event(chunk);
                }
            });
            e.give_back();
        }
        walk.settle();
        self.checked(walk.code);
        if astray {
            self.unproven.get_or_init(|| Unproven::PrunedFailure);
        }
        if walk.failed && !walk.done {
            self.failed();
            let outcome = self.failed_build(s);
            walk.build(outcome, None);
        }
        OrderedWalk::Walked(walk.built)
    }

    /// The builds of `s` from the model's own ordered walk
    fn named_builds(&self, walk: OrderedFn, s: &[u64], visit: &mut dyn FnMut(OrderedBuild<'_, [u64]>) -> bool) -> OrderedWalk {
        struct Walk<'v> {
            visit: &'v mut dyn FnMut(OrderedBuild<'_, [u64]>) -> bool,
            code: &'v LibraryCode,
            malformed: bool,
            /// A panic of the visitor, resumed once the model returns
            panic: Option<Box<dyn Any + Send>>,
        }
        #[allow(clippy::too_many_arguments, reason = "the model ABI's callback signature")]
        unsafe extern "C" fn emit(
            user: *mut c_void, slot: u32, copies: u32, outcome: u32, code: u32, site: u64, cursor: *const u64, cursor_len: usize, state: *const u64,
        ) -> u32 {
            // SAFETY: `user` is the `Walk` below
            let w = unsafe { &mut *user.cast::<Walk<'_>>() };
            if w.malformed || w.panic.is_some() {
                return 1;
            }
            // SAFETY: the ABI's emit contract: `cursor` holds `cursor_len` words and `state` a state
            let cursor = unsafe { items(cursor, cursor_len, "an ordered build's cursor") };
            // SAFETY: as above
            let state = unsafe { items(state, w.code.words, "an ordered build's state") };
            let (Ok(cursor), Ok(state), Some(outcome)) = (cursor, state, BuildOutcome::of_event(outcome, code, site)) else {
                w.malformed = true;
                return 1;
            };
            match catch_unwind(AssertUnwindSafe(|| (w.visit)(OrderedBuild { slot, copies, cursor, outcome, state }))) {
                Ok(stop) => u32::from(stop),
                Err(p) => {
                    w.panic = Some(p);
                    1
                }
            }
        }
        let mut w = Walk { visit, code: self, malformed: false, panic: None };
        // SAFETY: the ABI's traced_ordered contract; `w` outlives the call
        let built = unsafe { walk(self.ctx, s.as_ptr(), emit, (&raw mut w).cast()) };
        if let Some(p) = w.panic {
            resume_unwind(p);
        }
        if w.malformed { OrderedWalk::Malformed } else { OrderedWalk::Walked(built) }
    }

    fn pruned_fns(&self) -> Result<PrunedFns> {
        self.pruned.ok_or_else(|| eyre!("the model library reports no pruned state"))
    }
}

/// An ordered walk over the events of `successors`
struct Unnamed<'v> {
    visit: &'v mut dyn FnMut(OrderedBuild<'_, [u64]>) -> bool,
    /// The state of a build whose successor the model does not show
    blank: &'v [u64],
    built: u32,
    /// Whether the constraints discarded the last candidate, whose failure, if it has one, is
    /// the next event
    held: bool,
    /// The codes of the pruned candidates' failures, together
    code: u32,
    /// Whether a build failed, which ends the walk once the model returns
    failed: bool,
    /// Whether the visitor ended the walk
    done: bool,
}

impl Unnamed<'_> {
    fn ended(&self) -> bool {
        self.done || self.failed
    }

    fn event(&mut self, chunk: SuccessorChunk<'_>) {
        match chunk {
            SuccessorChunk::Pruned(code) => {
                self.held = false;
                self.code |= code;
                self.build(BuildOutcome::Pruned { code }, None);
            }
            SuccessorChunk::Constrained => {
                self.settle();
                self.held = !self.done;
            }
            SuccessorChunk::Overflow => {
                self.settle();
                self.failed = true;
            }
            SuccessorChunk::Kept(states) => {
                self.settle();
                for state in states.chunks_exact(self.blank.len()) {
                    if self.done {
                        return;
                    }
                    self.build(BuildOutcome::Kept, Some(state));
                }
            }
        }
    }

    /// Reports the candidate held, which fails no check
    fn settle(&mut self) {
        if std::mem::take(&mut self.held) {
            self.build(BuildOutcome::Pruned { code: 0 }, None);
        }
    }

    fn build(&mut self, outcome: BuildOutcome, state: Option<&[u64]>) {
        let cursor = [u64::from(self.built)];
        self.built = self.built.saturating_add(1);
        self.done = (self.visit)(OrderedBuild { slot: NO_SLOT, copies: 1, cursor: &cursor, outcome, state: state.unwrap_or(self.blank) });
    }
}

// SAFETY: the entry points match their documented signatures: the callbacks behind them do, by
// the ABI, for the states and buffers the caller passes, and run on any thread
unsafe impl CompiledCode for LibraryCode {
    fn entry(&self) -> Entry {
        Entry {
            invariants_hold: entry::invariants_hold,
            invariant_failed: self.invariant_failed.map(|_| entry::invariant_failed as _),
            fingerprint: entry::fingerprint,
            fingerprint_hi: match self.key {
                Key::Model { hi: None, .. } => None,
                Key::Model { hi: Some(_), .. } | Key::Canonical(_) | Key::Words => Some(entry::fingerprint_hi),
            },
            liveness: self.live.map(|live| LiveEntry {
                state: entry::live_state,
                step: entry::live_step,
                init: None,
                tableau: live.tableau.map(|_| entry::live_tableau as _),
                step_fault: self.faults.action.map(|_| entry::step_fault as _),
                atom_fault: None,
            }),
        }
    }

    fn successors(&self, s: &[u64], deliver: &mut dyn FnMut(SuccessorChunk<'_>)) {
        let mut noted = |chunk: SuccessorChunk<'_>| {
            match chunk {
                SuccessorChunk::Overflow => self.failed(),
                SuccessorChunk::Pruned(code) => _ = self.checked(code),
                SuccessorChunk::Kept(_) | SuccessorChunk::Constrained => {}
            }
            deliver(chunk);
        };
        if self.reenters {
            return self.stream(s, &mut noted);
        }
        let e = self.record(s, self.batch);
        e.each(&mut noted);
        e.give_back();
    }

    fn unproven(&self) -> Option<String> {
        self.unproven.get().map(Unproven::to_string)
    }

    fn traced_successors(&self, s: &[u64], visit: &mut dyn FnMut(u32, &[u64])) -> Result<()> {
        struct Traced {
            slots: Vec<u32>,
            states: Vec<u64>,
            words: usize,
            bad: Option<&'static str>,
        }
        unsafe extern "C" fn emit(user: *mut c_void, slot: u32, state: *const u64) {
            // SAFETY: `user` is the `Traced` below
            let t = unsafe { &mut *user.cast::<Traced>() };
            if let Some(why) = bad_state(state) {
                t.bad.get_or_insert(why);
                return;
            }
            t.slots.push(slot);
            // SAFETY: the ABI's emit contract
            t.states.extend_from_slice(unsafe { std::slice::from_raw_parts(state, t.words) });
        }
        let mut t = Traced { slots: Vec::new(), states: Vec::new(), words: self.words, bad: None };
        // SAFETY: the ABI's traced_successors contract; `t` outlives the call
        let status = unsafe { (self.traced)(self.ctx, s.as_ptr(), emit, (&raw mut t).cast()) };
        ensure!(status == 0, "status {status}");
        if let Some(why) = t.bad {
            bail!("it emitted {why}");
        }
        for (&slot, state) in t.slots.iter().zip(t.states.chunks_exact(self.words)) {
            visit(slot, state);
        }
        Ok(())
    }

    fn ordered_builds(&self, s: &[u64], visit: &mut dyn FnMut(OrderedBuild<'_, [u64]>) -> bool) -> OrderedWalk {
        match self.ordered {
            Some(walk) => self.named_builds(walk, s, visit),
            None => self.unnamed_builds(s, visit),
        }
    }

    fn traced_pruned(&self, s: &[u64], visit: &mut dyn FnMut(u32, u32, &[u64])) -> Result<()> {
        #[derive(Default)]
        struct Found {
            failures: Vec<(u32, u32, Vec<u64>)>,
            bad: Option<String>,
        }
        unsafe extern "C" fn emit(user: *mut c_void, slot: u32, code: u32, it: *const u64, it_len: usize) {
            // SAFETY: `user` is the `Found` below
            let found = unsafe { &mut *user.cast::<Found>() };
            // SAFETY: the ABI's emit contract: `it` holds `it_len` words
            match unsafe { items(it, it_len, "a pruned successor's cursor") } {
                Ok(it) => found.failures.push((slot, code, it.to_vec())),
                Err(e) => {
                    found.bad.get_or_insert(e.to_string());
                }
            }
        }
        let Some(fns) = self.pruned else {
            return Ok(());
        };
        let mut found = Found::default();
        // SAFETY: the ABI's pruned.traced contract; `found` outlives the call
        let status = unsafe { (fns.traced)(self.ctx, s.as_ptr(), emit, (&raw mut found).cast()) };
        ensure!(status == 0, "status {status}");
        if let Some(why) = found.bad {
            bail!(why);
        }
        for (slot, code, it) in found.failures {
            visit(slot, code, &it);
        }
        Ok(())
    }

    fn first_failure(&self, s: &[u64], _truncated: bool) -> Result<OverflowAction> {
        // SAFETY: the ABI's overflow_slot contract
        let slot = self.faults.slot.and_then(|f| unsafe { f(self.ctx, s.as_ptr()) }.checked_sub(1));
        Ok(match slot {
            None => OverflowAction::Unnamed,
            Some(slot) => {
                let code = self.fault_code(s);
                let site = self.fault_site(s);
                let (fault, flagged) = Fault::and_stage(code);
                let stage = match (flagged, site.map(classify_site)) {
                    (Stage::Next, Some(SiteRef::Generated)) if self.faults.names_view_by_site => Stage::Fingerprint,
                    (Stage::Next | Stage::Constraint | Stage::ActionConstraint | Stage::Fingerprint, _) => flagged,
                };
                OverflowAction::Slot { slot, fault, site, stage }
            }
        })
    }

    fn first_next_failure(&self, s: &[u64]) -> Result<NextOverflow> {
        let Some(next) = self.faults.next else {
            if !self.fails(s) {
                return Ok(NextOverflow::None);
            }
            return Ok(match self.first_failure(s, true)? {
                OverflowAction::Slot { slot, stage, .. } if stage.on_successor() => NextOverflow::Unknown { slot },
                failed @ (OverflowAction::Slot { .. } | OverflowAction::Unnamed) => NextOverflow::Action(failed),
            });
        };
        let mut slot = 0u32;
        // SAFETY: the ABI's overflow_next contract
        let code = unsafe { next(self.ctx, s.as_ptr(), &mut slot) } & self.faults.bits;
        let (fault, site) = match NextFault::decode(code) {
            None => return Ok(NextOverflow::None),
            Some(NextFault::Fork) => (Fault::Overflow, Some(warpspec_abi::FORK_SITE)),
            Some(NextFault::Check(cause)) => {
                let code = cause.to_base_code();
                (Fault::from_code(code).ok_or_else(|| eyre!("code {code:#x}, which the model ABI does not define"))?, None)
            }
        };
        if self.faults.names_view_by_site
            && let OverflowAction::Slot { slot: first, stage: Stage::Fingerprint, .. } = self.first_failure(s, true)?
            && first == slot
        {
            return Ok(NextOverflow::Unknown { slot });
        }
        Ok(NextOverflow::Action(OverflowAction::Slot { slot, fault, site, stage: Stage::Next }))
    }

    fn decode_var(&self, s: &[u64], var: usize, out: &mut ValueWriter) -> Result<()> {
        // SAFETY: the ABI's decode_var contract; the visitor's user outlives the call
        visited(out, |user| unsafe { (self.decode)(self.ctx, s.as_ptr(), var, &VISITOR, user) })
    }

    fn decode_pruned_var(&self, s: &[u64], slot: u32, it: &[u64], var: usize, out: &mut ValueWriter) -> Result<()> {
        let decode = self.pruned_fns()?.decode;
        // SAFETY: the ABI's pruned.decode_var contract; the visitor's user outlives the call
        visited(out, |user| unsafe { decode(self.ctx, s.as_ptr(), slot, it.as_ptr(), it.len(), var, &VISITOR, user) })
    }

    fn decode_init_pruned_var(&self, j: usize, var: usize, out: &mut ValueWriter) -> Result<()> {
        let decode = self.pruned_fns()?.decode_init;
        // SAFETY: the ABI's pruned.decode_init_var contract; the visitor's user outlives the call
        visited(out, |user| unsafe { decode(self.ctx, j, var, &VISITOR, user) })
    }

    fn decode_failed_var(&self, s: &[u64], var: usize, out: &mut ValueWriter) -> Result<()> {
        let decode = self.faults.decode.ok_or_else(|| eyre!("the model library cannot decode the successor its CONSTRAINT or ACTION_CONSTRAINT stopped on"))?;
        // SAFETY: the ABI's decode_overflow_var contract; the visitor's user outlives the call
        visited(out, |user| unsafe { decode(self.ctx, s.as_ptr(), var, &VISITOR, user) })
    }

    fn arena(&self) -> Option<&dyn ModelArena> {
        self.arena.is_some().then_some(self)
    }

    fn start_runtime(&self) {
        if let Some(start) = self.start {
            // SAFETY: the ABI's start contract
            unsafe { start(self.ctx) };
        }
    }
}

impl ModelArena for LibraryCode {
    fn export(&self) -> std::result::Result<Vec<u8>, ArenaUnanswered> {
        let Some(arena) = &self.arena else {
            return Err(ArenaUnanswered::Internal("the model library has no arena".into()));
        };
        match self.written(arena.export) {
            (0, bytes) => Ok(bytes),
            (status, _) => Err(self
                .unanswered()
                .unwrap_or_else(|| ArenaUnanswered::Internal(format!("the model library's intern.export failed with status {status}")))),
        }
    }

    fn install(&self, bytes: &[u8]) -> std::result::Result<(), String> {
        let Some(arena) = &self.arena else {
            return Err("the model library has no arena".into());
        };
        // SAFETY: the ABI's install contract; `bytes` outlives the call
        match unsafe { (arena.install)(self.ctx, bytes.as_ptr(), bytes.len()) } {
            0 => Ok(()),
            status => Err(format!("the model refused the checkpoint's interned values (status {status})")),
        }
    }

    fn unanswered(&self) -> Option<ArenaUnanswered> {
        match &self.arena.as_ref()?.answers {
            ArenaAnswers::Told(unanswered) => {
                let (status, why) = self.written(*unanswered);
                let why = String::from_utf8_lossy(&why).into_owned();
                match status {
                    0 => None,
                    1 => Some(ArenaUnanswered::Unsettled(why)),
                    2 => Some(ArenaUnanswered::Internal(why)),
                    status => self.broke(format_args!("intern.unanswered returned {status}, which the ABI does not define")),
                }
            }
            ArenaAnswers::Untold { raised } => raised.load(Ordering::Relaxed).then(|| {
                ArenaUnanswered::Unsettled(
                    "the model library raised an error, and does not say whether it is TLC's or an operation its interned-value arena could not answer".into(),
                )
            }),
        }
    }
}

impl LibraryCode {
    /// The status of `callback`, and the bytes it wrote
    fn written(&self, callback: WriteFn) -> (u32, Vec<u8>) {
        unsafe extern "C" fn write(user: *mut c_void, bytes: *const u8, len: usize) {
            // SAFETY: `user` is the `Vec` below, and the ABI's write contract
            if let Ok(bytes) = unsafe { items(bytes, len, "written bytes") } {
                unsafe { &mut *user.cast::<Vec<u8>>() }.extend_from_slice(bytes);
            }
        }
        let mut out = Vec::new();
        // SAFETY: the ABI's contract for a callback that writes; `out` outlives the call
        let status = unsafe { callback(self.ctx, write, (&raw mut out).cast()) };
        (status, out)
    }
}

/// The entry points a search calls on every state, each reaching the active library
mod entry {
    use super::{Key, active};

    pub(super) unsafe extern "C" fn invariants_hold(s: *const u64) -> u32 {
        let l = active();
        // SAFETY: the ABI's invariants_hold contract
        l.checked(unsafe { (l.invariants)(l.ctx, s) })
    }

    pub(super) unsafe extern "C" fn invariant_failed(s: *const u64, k: u32) -> u32 {
        let l = active();
        // SAFETY: the ABI's invariant_failed contract
        l.invariant_failed.map_or(0, |f| l.checked(unsafe { f(l.ctx, s, k) }))
    }

    pub(super) unsafe extern "C" fn fingerprint(s: *const u64) -> u64 {
        let l = active();
        // SAFETY: the ABI's fingerprint and canonicalize contracts, and `s` holds a state
        unsafe {
            match l.key {
                Key::Model { lo, .. } => lo(l.ctx, s),
                Key::Canonical(canonicalize) => l.canonical(canonicalize, s, super::hash_words),
                Key::Words => super::hash_words(std::slice::from_raw_parts(s, l.words)),
            }
        }
    }

    pub(super) unsafe extern "C" fn fingerprint_hi(s: *const u64) -> u64 {
        let l = active();
        // SAFETY: as `fingerprint`'s
        unsafe {
            match l.key {
                Key::Model { hi, .. } => hi.map_or(0, |hi| hi(l.ctx, s)),
                Key::Canonical(canonicalize) => l.canonical(canonicalize, s, super::hash_words_hi),
                Key::Words => super::hash_words_hi(std::slice::from_raw_parts(s, l.words)),
            }
        }
    }

    pub(super) unsafe extern "C" fn live_state(s: *const u64, init: bool, out: *mut u64) -> u32 {
        let l = active();
        // SAFETY: the ABI's live_state contract
        l.live.map_or(0, |f| l.tested(unsafe { (f.state)(l.ctx, s, init, out) }))
    }

    pub(super) unsafe extern "C" fn live_step(s: *const u64, t: *const u64, real: bool, out: *mut u64) -> u32 {
        let l = active();
        // SAFETY: the ABI's live_step contract
        l.live.map_or(0, |f| l.tested(unsafe { (f.step)(l.ctx, s, t, real, out) }))
    }

    pub(super) unsafe extern "C" fn live_tableau(s: *const u64, out: *mut u64) -> u32 {
        let l = active();
        // SAFETY: the ABI's live_tableau contract
        l.live.and_then(|f| f.tableau).map_or(0, |f| l.tested(unsafe { f(l.ctx, s, out) }))
    }

    pub(super) unsafe extern "C" fn step_fault(s: *const u64, t: *const u64) -> u32 {
        let l = active();
        // SAFETY: the ABI's action_fault contract
        l.faults.action.map_or(0, |f| unsafe { f(l.ctx, s, t) }) & l.faults.bits
    }
}

/// The fingerprint of the words of a state with no `fingerprint` callback: a nonzero hash, as a
/// generated model's
fn hash_words(words: &[u64]) -> u64 {
    fn fmix(mut x: u64) -> u64 {
        x ^= x >> 30;
        x = x.wrapping_mul(0xbf58_476d_1ce4_e5b9);
        x ^= x >> 27;
        x = x.wrapping_mul(0x94d0_49bb_1331_11eb);
        x ^ (x >> 31)
    }
    let h = words.iter().fold(0x243f_6a88_85a3_08d3u64, |h, &w| fmix(h ^ w));
    if h == 0 { 1 } else { h }
}

/// The second hash of the words of a state with no `fingerprint` callback, as a generated
/// model's `fingerprint_hi`: its own seed and MurmurHash3's finalizer, never 0
fn hash_words_hi(words: &[u64]) -> u64 {
    fn fmix_hi(mut x: u64) -> u64 {
        x ^= x >> 33;
        x = x.wrapping_mul(0xff51_afd7_ed55_8ccd);
        x ^= x >> 33;
        x = x.wrapping_mul(0xc4ce_b9fe_1a85_ec53);
        x ^ (x >> 33)
    }
    let h = words.iter().fold(0x6a09_e667_f3bc_c909u64, |h, &w| fmix_hi(h ^ w));
    if h == 0 { 1 } else { h }
}

/// The event `successors` emits as `kind` with `state`
///
/// # Safety
/// A non-null `state` must point at `words` readable words for a kept successor, and at one for
/// a pruned successor's failure
unsafe fn event<'a>(kind: u32, state: *const u64, words: usize) -> std::result::Result<SuccessorChunk<'a>, String> {
    match StepEvent::from_u32(kind) {
        Some(StepEvent::Kept) => match bad_state(state) {
            Some(why) => Err(format!("a kept successor with {why}")),
            // SAFETY: the caller's contract
            None => Ok(SuccessorChunk::Kept(unsafe { std::slice::from_raw_parts(state, words) })),
        },
        Some(StepEvent::Constrained) => Ok(SuccessorChunk::Constrained),
        Some(StepEvent::Overflow) => Ok(SuccessorChunk::Overflow),
        Some(StepEvent::Pruned) => match bad_state(state) {
            Some(why) => Err(format!("a pruned successor's failure with {why}")),
            // SAFETY: the caller's contract
            None => Ok(SuccessorChunk::Pruned(unsafe { state.read() } as u32)),
        },
        None => Err(format!("successor event {kind}, which the model ABI does not define")),
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Tag {
    /// This many consecutive kept successors
    Kept(usize),
    Constrained,
    Overflow,
    Pruned(u32),
}

/// What one `successors` call emitted
#[derive(Default)]
struct Events {
    words: usize,
    tags: Vec<Tag>,
    /// The kept successors' words, back to back
    states: Vec<u64>,
    /// The first emit that broke the contract
    bad: Option<String>,
}

thread_local! {
    /// Each search thread's event buffer, kept between calls so its allocation is reused
    static SPARE: Cell<Option<Events>> = const { Cell::new(None) };
}

// it only records, so no runner code (and no panic) runs inside the model's frames
unsafe extern "C" fn record_event(user: *mut c_void, kind: u32, state: *const u64) {
    // SAFETY: `user` is the `Events` `LibraryCode::record` passed
    let e = unsafe { &mut *user.cast::<Events>() };
    // SAFETY: the ABI's emit contract
    match unsafe { event(kind, state, e.words) } {
        Ok(SuccessorChunk::Kept(state)) => {
            e.states.extend_from_slice(state);
            e.keep(1);
        }
        Ok(SuccessorChunk::Constrained) => e.tags.push(Tag::Constrained),
        Ok(SuccessorChunk::Overflow) => e.tags.push(Tag::Overflow),
        Ok(SuccessorChunk::Pruned(code)) => e.tags.push(Tag::Pruned(code)),
        Err(why) => {
            e.bad.get_or_insert(why);
        }
    }
}

impl Events {
    fn take(words: usize) -> Self {
        let mut e = SPARE.take().unwrap_or_default();
        e.words = words;
        e
    }

    fn give_back(mut self) {
        self.tags.clear();
        self.states.clear();
        self.bad = None;
        SPARE.set(Some(self));
    }

    fn keep(&mut self, n: usize) {
        match self.tags.last_mut() {
            Some(Tag::Kept(run)) => *run += n,
            Some(Tag::Constrained | Tag::Overflow | Tag::Pruned(_)) | None => self.tags.push(Tag::Kept(n)),
        }
    }

    /// Records the events of `b`, a batch `successors_batch` handed over
    ///
    /// # Safety
    /// `b`'s pointers must follow the ABI: `n_kept` states at `kept`, and `n_events` events at
    /// a non-null `events`
    unsafe fn push_batch(&mut self, b: &SuccessorBatch) {
        // SAFETY: the caller's contract
        if let Err(e) = unsafe { self.try_push_batch(b) } {
            self.bad.get_or_insert(e.to_string());
        }
    }

    unsafe fn try_push_batch(&mut self, b: &SuccessorBatch) -> Result<()> {
        let len = b.n_kept.checked_mul(self.words).ok_or_else(|| eyre!("a batch of {} kept successors", b.n_kept))?;
        // SAFETY: the caller's contract
        self.states.extend_from_slice(unsafe { items(b.kept, len, "a batch's kept successors")? });
        if b.events.is_null() && b.n_events == 0 {
            if b.n_kept > 0 {
                self.keep(b.n_kept);
            }
            return Ok(());
        }
        let mut n_kept = 0usize;
        // SAFETY: the caller's contract
        for &event in unsafe { items(b.events, b.n_events, "a batch's events")? } {
            let (kind, code) = (event as u32, (event >> 32) as u32);
            match StepEvent::from_u32(kind) {
                Some(StepEvent::Pruned) => self.tags.push(Tag::Pruned(code)),
                Some(StepEvent::Kept | StepEvent::Constrained | StepEvent::Overflow) if code != 0 => bail!("successor event {kind} with code {code:#x}"),
                Some(StepEvent::Kept) => {
                    n_kept += 1;
                    self.keep(1);
                }
                Some(StepEvent::Constrained) => self.tags.push(Tag::Constrained),
                Some(StepEvent::Overflow) => self.tags.push(Tag::Overflow),
                None => bail!("successor event {kind}, which the model ABI does not define"),
            }
        }
        ensure!(n_kept == b.n_kept, "a batch of {} kept successors whose events name {n_kept}", b.n_kept);
        Ok(())
    }

    fn each(&self, deliver: &mut dyn FnMut(SuccessorChunk<'_>)) {
        self.deliver(&[], deliver);
    }

    /// Delivers the events with each candidate the constraints discarded beside its failure, and
    /// tells whether every failure has one: a run of candidates may come before the failures of
    /// its last ones, and a failure past any other event names no candidate
    fn in_order(&self, deliver: &mut dyn FnMut(SuccessorChunk<'_>)) -> bool {
        let mut open = Vec::new();
        let mut moved = Vec::new();
        let mut failures = 0;
        for (i, tag) in self.tags.iter().enumerate() {
            match tag {
                Tag::Constrained => open.push(i),
                Tag::Pruned(_) => {
                    failures += 1;
                    moved.extend(open.pop());
                }
                Tag::Kept(_) | Tag::Overflow => open.clear(),
            }
        }
        moved.sort_unstable();
        self.deliver(&moved, deliver);
        moved.len() == failures
    }

    /// Delivers the events but those at `without`, in ascending order
    fn deliver(&self, without: &[usize], deliver: &mut dyn FnMut(SuccessorChunk<'_>)) {
        let mut without = without.iter().copied().peekable();
        let mut states = self.states.as_slice();
        for (i, &tag) in self.tags.iter().enumerate() {
            if without.next_if_eq(&i).is_some() {
                continue;
            }
            deliver(match tag {
                Tag::Kept(run) => {
                    let (kept, rest) = states.split_at(run * self.words);
                    states = rest;
                    SuccessorChunk::Kept(kept)
                }
                Tag::Constrained => SuccessorChunk::Constrained,
                Tag::Overflow => SuccessorChunk::Overflow,
                Tag::Pruned(code) => SuccessorChunk::Pruned(code),
            });
        }
    }
}

/// What a `ValueVisitor` call reaches: the value being built, and the first call that broke the
/// contract
struct Visited<'a> {
    out: &'a mut ValueWriter,
    bad: Option<String>,
}

/// Runs a decode callback, `call` with the visitor's user, into `out`
fn visited(out: &mut ValueWriter, call: impl FnOnce(*mut c_void) -> u32) -> Result<()> {
    let mut v = Visited { out, bad: None };
    let status = call((&raw mut v).cast());
    ensure!(status == 0, "the model library's decoder failed with status {status}");
    if let Some(why) = v.bad {
        bail!(why);
    }
    Ok(())
}

static VISITOR: ValueVisitor = {
    unsafe fn of<'a>(user: *mut c_void) -> &'a mut Visited<'a> {
        // SAFETY: `user` is the `Visited` `visited` passed
        unsafe { &mut *user.cast::<Visited<'a>>() }
    }
    unsafe fn read(v: &mut Visited<'_>, s: StrRef) -> String {
        // SAFETY: the ABI's visitor contract
        unsafe { text(s, "decoded string") }.unwrap_or_else(|e| {
            v.bad.get_or_insert(e.to_string());
            String::new()
        })
    }
    unsafe extern "C" fn int(user: *mut c_void, v: i64) {
        unsafe { of(user) }.out.int(v);
    }
    unsafe extern "C" fn boolean(user: *mut c_void, v: bool) {
        unsafe { of(user) }.out.boolean(v);
    }
    unsafe extern "C" fn string(user: *mut c_void, s: StrRef) {
        let v = unsafe { of(user) };
        let s = unsafe { read(v, s) };
        v.out.string(&s);
    }
    unsafe extern "C" fn model_value(user: *mut c_void, s: StrRef) {
        let v = unsafe { of(user) };
        let s = unsafe { read(v, s) };
        v.out.model_value(&s);
    }
    unsafe extern "C" fn open(user: *mut c_void, kind: u32) {
        let v = unsafe { of(user) };
        v.out.open(match kind {
            KIND_SET => trace::Kind::Set,
            KIND_SEQ => trace::Kind::Seq,
            KIND_REC => trace::Kind::Rec,
            KIND_FUN => trace::Kind::Fun,
            k => {
                v.bad.get_or_insert(format!("value kind {k} is none of the ABI's"));
                return;
            }
        });
    }
    unsafe extern "C" fn field(user: *mut c_void, s: StrRef) {
        let v = unsafe { of(user) };
        let s = unsafe { read(v, s) };
        v.out.field(&s);
    }
    unsafe extern "C" fn close(user: *mut c_void) {
        unsafe { of(user) }.out.close();
    }
    ValueVisitor { int, boolean, string, model_value, open, field, close }
};
