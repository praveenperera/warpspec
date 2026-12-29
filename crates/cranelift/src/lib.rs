//! warpspec-cranelift: a CPU backend that compiles a lowered model ([`warpspec_lir::ir::Module`])
//! to native code in-process with Cranelift, with no rustc and no C compiler
//!
//! [`CompiledModel::compile`] translates the model's three entry points, `successors`,
//! `invariants_hold` and `fingerprint`, to Cranelift IR (see `lower.rs` for how) and JIT-compiles
//! them for the host. Each is exposed as an `extern "C"` function over a state's packed words,
//! so a host can call them through plain function pointers ([`EntryPoints`]):
//!
//! - `successors(s: *const u64, sink: *mut Sink) -> u32` appends each successor that satisfies
//!   the CONSTRAINT to the [`Sink`]'s buffer and returns the successors Next generated
//! - `invariants_hold(s: *const u64) -> u32` is 0 when every invariant holds, else the code of
//!   the first that fails
//! - `fingerprint(s: *const u64) -> u64` is the state's fingerprint
//! - `invariant_failed(s: *const u64, k: u32) -> u32` is the `invariants_hold` code of the
//!   invariant at the 1-based index `k` alone, so a host can report every invariant an initial
//!   state violates, as TLC's `-continue` does
//!
//! Before translation, warpspec-lir's optimizer (`warpspec_lir::opt`) folds and forwards
//! what it can and replaces each boolean the model computes from a few small bit-fields with
//! a lookup in its truth table, the factoring LLVM's known-bits reasoning does for rustc and
//! Cranelift's optimizer does not
//!
//! [`TracedModel`] compiles `traced_successors` apart, for counterexample traces only, and
//! [`LiveModel`] the liveness pass's atoms `live_state` and `live_step`, for a model whose
//! PROPERTIES need that pass.
//!
//! A model that runs TLC's `TLCGet`, `TLCSet`, `Print` or `PrintT` calls the checker's runtime
//! ([`warpspec_lir::ir::HostFn`]); it is compiled against the addresses of the runtime's
//! functions ([`Runtime`]), which it calls indirectly, and has a fourth entry point,
//! `rt_start() -> u64`, which replays what Init printed and set
//!
//! A model whose values have no packed shape calls its interned-value arena
//! ([`warpspec_lir::ir::ArenaFn`]); it is compiled against an [`Arena`] in this process,
//! seeded as the generated model seeds its own, which every compilation of the model shares
//! through [`Hosts`] so the handles in its states mean the same values to each
//!
//! The code is compiled to a relocatable image ([`ModelImage`]): position-independent code,
//! its constants and a table of what it calls outside itself (the runtime, the arena), which loads at any address
//! with no linker. [`wscode`] keeps one on disk, so a later process loads the model in well
//! under a millisecond rather than compiling it again
//!
//! [`bfs`] is a small single-threaded breadth-first search over these entry points with TLC's
//! counts, the reference the tests and the benchmark (`examples/bench.rs`) run. Only a verdict
//! model ([`CompiledModel`]) enters its search; a probe ([`CompiledProbe`]) only counts states
//! ([`bfs::count`])

use std::collections::HashMap;
use std::ffi::c_void;
use std::fmt;
use std::sync::Arc;
use std::time::{Duration, Instant};

use cranelift_codegen::ir::{AbiParam, Signature, types};
use cranelift_codegen::isa::CallConv;
use warpspec_lir::ir::{ConstVal, Func, HostFn, Int, Intern, Meta, Module, Pass, Ty};
use warpspec_lir::{ProbeModule, Purpose, Verified, VerifiedModule};

use crate::image::{Code, Export, Image, Loaded};

pub mod bfs;
mod exec;
mod image;
mod intern;
mod live;
mod lower;
mod traced;
pub mod wscode;

pub use image::target_id;
pub use intern::Arena;
pub use live::{
    LiveAtomFaultFn, LiveImage, LiveInitFn, LiveModel, LiveStateFn, LiveStepFaultFn, LiveStepFn,
    LiveTableauFn,
};
pub use traced::{FirstFailure, TracedImage, TracedModel};

/// The addresses of the checker's runtime functions, in [`HostFn::ALL`]'s order, which compiled
/// code calls
#[derive(Clone, Copy, Debug)]
pub struct Runtime([usize; HostFn::ALL.len()]);

impl From<warpspec_lir::cpu::RuntimeHooks> for Runtime {
    fn from(hooks: warpspec_lir::cpu::RuntimeHooks) -> Self {
        Self(hooks.addresses())
    }
}

impl Runtime {
    /// A runtime of these function addresses, in [`HostFn::ALL`]'s order
    ///
    /// # Safety
    ///
    /// Each address must be that of an `extern "C"` function of the signature [`HostFn::sig`]
    /// gives for its [`HostFn`], which lives as long as any model compiled against it and may
    /// be called from any thread that runs the model; compiled code calls it with no further
    /// check
    pub unsafe fn new(addrs: [usize; HostFn::ALL.len()]) -> Self {
        Runtime(addrs)
    }

    pub(crate) fn addr(&self, f: HostFn) -> usize {
        let i = HostFn::ALL
            .iter()
            .position(|&g| g == f)
            .expect("every HostFn is in ALL");
        self.0[i]
    }
}

/// What compiled code calls outside itself: the checker's runtime and the model's arena
#[derive(Clone, Default)]
pub struct Hosts {
    /// For a model that calls the checker's runtime
    pub runtime: Option<Runtime>,
    /// For a model that calls its arena; every compilation of one model (its search, traced
    /// successors and liveness atoms) must share it
    pub arena: Option<Arc<Arena>>,
}

impl Hosts {
    /// The runtime `runtime` and a new arena for a model `m` that calls one
    pub fn new(m: &Module, runtime: Option<Runtime>) -> Hosts {
        Hosts {
            runtime,
            arena: m.intern.as_ref().map(Arena::new),
        }
    }
}

/// `rt_start() -> u64`
pub type RtStartFn = unsafe extern "C" fn() -> u64;

/// Why a model could not be compiled: the item (function or constant) and the reason
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Error {
    /// The model function or constant the error is in, or `module` for the model as a whole
    pub item: String,
    pub reason: String,
}

impl Error {
    fn new(item: impl Into<String>, reason: impl Into<String>) -> Self {
        Error {
            item: item.into(),
            reason: reason.into(),
        }
    }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.item, self.reason)
    }
}

impl std::error::Error for Error {}

/// Where `successors` puts what it produces, shared with the compiled code by layout
///
/// The compiled code appends each emitted state's `words` words at `states + len * words`,
/// calling `grow` first whenever `len == cap`; `grow` must leave `cap > len` (it may move
/// `states` or drain it and reset `len`). Code compiled with a [`Runtime`] also calls
/// `grow` after each append to deliver it immediately. The compiled code adds one to
/// `generated` per successor Next generates, calls `sync_emit` before storing an
/// emitted state whenever `generated != fast_gen + 1` so constrained states stay in order,
/// calls `on_overflow` per successor whose value leaves the range its encoding holds, and
/// calls `pruned` with the code of each failed check on a successor the CONSTRAINT or
/// ACTION_CONSTRAINT pruned, which only code lowered with its pruned checks reports.
/// [`StateBuf`] is a safe owner of one
#[repr(C)]
#[derive(Debug)]
pub struct Sink {
    pub states: *mut u64,
    /// States in `states`
    pub len: u64,
    /// States `states` has room for
    pub cap: u64,
    pub generated: u64,
    pub overflow: u64,
    pub grow: unsafe extern "C" fn(*mut Sink),
    /// The states emitted before the first overflow; meaningful once `overflow` is nonzero
    pub overflow_at: u64,
    pub pruned: unsafe extern "C" fn(*mut Sink, u32),
    /// Fast-path generated count: equals `len` while every generated successor has been kept
    /// in order; set to `u64::MAX - 1` once ordered events are recorded
    pub fast_gen: u64,
    /// Called on the slow path of `Emit` whenever `generated != fast_gen + 1`
    pub sync_emit: unsafe extern "C" fn(*mut Sink),
    /// Called on `Overflow`, to record the overflow in event order
    pub on_overflow: unsafe extern "C" fn(*mut Sink),
}

/// Byte offsets of [`Sink`]'s fields, as the compiled code addresses them
pub(crate) mod sink_layout {
    pub const STATES: i32 = 0;
    pub const LEN: i32 = 8;
    pub const CAP: i32 = 16;
    pub const GENERATED: i32 = 24;
    pub const OVERFLOW: i32 = 32;
    pub const GROW: i32 = 40;
    pub const OVERFLOW_AT: i32 = 48;
    pub const PRUNED: i32 = 56;
    pub const FAST_GEN: i32 = 64;
    pub const SYNC_EMIT: i32 = 72;
    pub const ON_OVERFLOW: i32 = 80;
}

const _: () = {
    assert!(std::mem::offset_of!(Sink, states) == sink_layout::STATES as usize);
    assert!(std::mem::offset_of!(Sink, len) == sink_layout::LEN as usize);
    assert!(std::mem::offset_of!(Sink, cap) == sink_layout::CAP as usize);
    assert!(std::mem::offset_of!(Sink, generated) == sink_layout::GENERATED as usize);
    assert!(std::mem::offset_of!(Sink, overflow) == sink_layout::OVERFLOW as usize);
    assert!(std::mem::offset_of!(Sink, grow) == sink_layout::GROW as usize);
    assert!(std::mem::offset_of!(Sink, overflow_at) == sink_layout::OVERFLOW_AT as usize);
    assert!(std::mem::offset_of!(Sink, pruned) == sink_layout::PRUNED as usize);
    assert!(std::mem::offset_of!(Sink, fast_gen) == sink_layout::FAST_GEN as usize);
    assert!(std::mem::offset_of!(Sink, sync_emit) == sink_layout::SYNC_EMIT as usize);
    assert!(std::mem::offset_of!(Sink, on_overflow) == sink_layout::ON_OVERFLOW as usize);
};

/// One successor event in the order the compiled code generated it
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SinkEvent {
    /// A successor Next generated that the CONSTRAINT kept (corresponds to the next state in
    /// [`StateBuf::states`])
    Kept,
    /// A successor Next generated that the CONSTRAINT or ACTION_CONSTRAINT pruned (or an
    /// intermediate `\cdot` state)
    Constrained,
    /// A successor whose value left the range its encoding holds
    Overflow,
    /// A pruned successor failed a check TLC still makes on it, with this code
    Pruned(u32),
}

/// A growable buffer of states behind a [`Sink`], for one `successors` call at a time
#[repr(C)]
pub struct StateBuf {
    // first, so `grow` can reach the buffer from the sink pointer the compiled code passes
    sink: Sink,
    words: usize,
    store: Vec<u64>,
    /// Where callbacks hand what they take out, during [`StateBuf::forward`]
    forward: Option<Forward>,
    /// Whether `events` has been activated for this call (non-plain event stream)
    has_events: bool,
    /// How many `sink.generated` increments have been accounted for in `events` or `forward`
    synced_gen: u64,
    /// Ordered events for a non-plain call; empty when every generated successor was kept
    events: Vec<SinkEvent>,
    /// The failed checks on pruned successors since the last clear, in order
    pruned: Vec<PrunedAt>,
}

/// A failed check on a successor the CONSTRAINT or ACTION_CONSTRAINT pruned, placed among the
/// kept states and overflows the compiled code met before it
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PrunedAt {
    /// The states emitted before it
    pub at: usize,
    /// The overflows met before it
    pub overflows: u64,
    /// The failure's code, as `Sink::pruned` takes it
    pub code: u32,
}

/// What [`StateBuf::forward`] hands on, in the order the compiled code met it
#[derive(Clone, Copy, Debug)]
pub enum Forwarded<'a> {
    /// A successor whose value left the range its encoding holds
    Overflow,
    /// One kept state, or consecutive kept states in [`StateBuf::forward_chunks`]
    State(&'a [u64]),
    /// A successor the CONSTRAINT or ACTION_CONSTRAINT pruned (or an intermediate `\cdot`
    /// state)
    Constrained,
    /// A successor the CONSTRAINT or ACTION_CONSTRAINT pruned failed a check TLC still makes
    /// on it, with this code
    Pruned(u32),
}

/// A callback for each item, by a context pointer and a function of it
#[derive(Clone, Copy)]
struct Forward {
    ctx: *mut std::ffi::c_void,
    each: unsafe fn(*mut std::ffi::c_void, Forwarded<'_>),
}

impl StateBuf {
    /// An empty buffer of `words`-word states
    pub fn new(words: usize) -> Self {
        assert!(words > 0, "a state has at least one word");
        let mut store = Vec::with_capacity(words * 64);
        StateBuf {
            sink: Sink {
                states: store.as_mut_ptr(),
                len: 0,
                cap: (store.capacity() / words) as u64,
                generated: 0,
                overflow: 0,
                grow: grow_state_buf,
                overflow_at: 0,
                pruned: pruned_state_buf,
                fast_gen: 0,
                sync_emit: sync_emit_state_buf,
                on_overflow: overflow_state_buf,
            },
            words,
            store,
            forward: None,
            has_events: false,
            synced_gen: 0,
            events: Vec::new(),
            pruned: Vec::new(),
        }
    }

    /// Empties the buffer and its counts
    pub fn clear(&mut self) {
        self.store.clear();
        self.sync();
        self.sink.generated = 0;
        self.sink.overflow = 0;
        self.sink.overflow_at = 0;
        self.sink.fast_gen = 0;
        self.forward = None;
        self.has_events = false;
        self.synced_gen = 0;
        self.events.clear();
        self.pruned.clear();
    }

    /// Switches from the plain-kept fast path to recording the exact event stream, backfilling
    /// the kept states already emitted
    fn activate_events(&mut self) {
        if !self.has_events {
            self.has_events = true;
            let kept = self.sink.len as usize;
            self.events.reserve(kept + 4);
            for _ in 0..kept {
                self.events.push(SinkEvent::Kept);
            }
            self.synced_gen = kept as u64;
            // disable the inline fast path for every remaining Emit in this call
            self.sink.fast_gen = u64::MAX - 1;
        }
    }

    /// Points the sink at the store as it is now
    fn sync(&mut self) {
        self.sink.states = self.store.as_mut_ptr();
        self.sink.len = (self.store.len() / self.words) as u64;
        self.sink.cap = (self.store.capacity() / self.words) as u64;
    }

    /// The sink for compiled code; [`StateBuf::finish`] must follow the call before the buffer
    /// is read
    pub fn sink(&mut self) -> *mut Sink {
        self.sync();
        // derived from the whole buffer, not the field, so grow_state_buf may reach the rest
        // of the StateBuf through it; the sink is the first field of the repr(C) struct
        std::ptr::from_mut(self).cast::<Sink>()
    }

    /// Takes in what compiled code appended through [`StateBuf::sink`]
    ///
    /// # Safety
    /// Only the compiled code, following the [`Sink`] contract, may have written the sink since
    /// [`StateBuf::sink`]
    pub unsafe fn finish(&mut self) {
        debug_assert!(self.sink.len <= self.sink.cap);
        // the compiled code wrote `len` whole states below `cap`
        unsafe { self.store.set_len(self.sink.len as usize * self.words) };
        if self.has_events {
            for _ in self.synced_gen..self.sink.generated {
                self.events.push(SinkEvent::Constrained);
            }
            self.synced_gen = self.sink.generated;
        } else if self.sink.generated > self.sink.len {
            self.activate_events();
            for _ in self.synced_gen..self.sink.generated {
                self.events.push(SinkEvent::Constrained);
            }
            self.synced_gen = self.sink.generated;
        }
    }

    /// Runs `run` on an empty buffer's sink, handing `each` every state the compiled code
    /// appends and every constrained state, overflow and pruned failure it meets, in order, as
    /// soon as a model compiled with a [`Runtime`] appends it or a chunk fills, and the
    /// rest once `run` returns; the buffer holds no states afterwards, and its counts are the
    /// call's
    ///
    /// # Safety
    /// `run` may only call compiled code on the sink, which keeps the [`Sink`] contract
    pub unsafe fn forward<F: FnMut(Forwarded<'_>)>(
        &mut self,
        each: &mut F,
        run: impl FnOnce(*mut Sink),
    ) {
        let words = self.words;
        // SAFETY: the caller keeps the sink contract
        unsafe {
            self.forward_chunks(
                &mut |event| match event {
                    Forwarded::State(chunk) => {
                        for state in chunk.chunks_exact(words) {
                            each(Forwarded::State(state));
                        }
                    }
                    other => each(other),
                },
                run,
            );
        }
    }

    /// Like [`Self::forward`], with each run of kept states delivered as a
    /// contiguous slice of whole states, split at the forwarding buffer limit
    ///
    /// # Safety
    /// As for [`Self::forward`]
    pub unsafe fn forward_chunks<F: FnMut(Forwarded<'_>)>(
        &mut self,
        each: &mut F,
        run: impl FnOnce(*mut Sink),
    ) {
        /// # Safety
        /// `ctx` is the `F` `forward_chunks` borrowed
        unsafe fn call<F: FnMut(Forwarded<'_>)>(ctx: *mut std::ffi::c_void, x: Forwarded<'_>) {
            // SAFETY: the caller's contract
            unsafe { (*ctx.cast::<F>())(x) }
        }
        struct ResetForward<'a>(&'a mut StateBuf);
        impl Drop for ResetForward<'_> {
            fn drop(&mut self) {
                self.0.forward = None;
            }
        }
        self.clear();
        self.forward = Some(Forward {
            ctx: std::ptr::from_mut(each).cast(),
            each: call::<F>,
        });
        {
            let guard = ResetForward(self);
            run(guard.0.sink());
        }
        debug_assert!(self.sink.len <= self.sink.cap);
        // not `finish`, which would record the trailing constrained states as events this
        // call never reads and count them as handed on
        // SAFETY: the caller's contract; the compiled code wrote `len` whole states below `cap`
        unsafe { self.store.set_len(self.sink.len as usize * self.words) };
        if !self.store.is_empty() {
            each(Forwarded::State(&self.store));
        }
        self.synced_gen = (self.synced_gen + self.sink.len).min(self.sink.generated);
        for _ in self.synced_gen..self.sink.generated {
            each(Forwarded::Constrained);
        }
        self.synced_gen = self.sink.generated;
        self.store.clear();
        self.events.clear();
        self.has_events = false;
    }

    /// Appends one state, as a Rust sink does
    pub fn push(&mut self, s: &[u64]) {
        debug_assert_eq!(s.len(), self.words);
        let len = (self.store.len() / self.words) as u64;
        self.sink.len = len;
        if self.has_events || self.sink.generated != self.sink.fast_gen.wrapping_add(1) {
            self.activate_events();
            let before = self.sink.generated.saturating_sub(1);
            for _ in self.synced_gen..before {
                self.events.push(SinkEvent::Constrained);
            }
            self.events.push(SinkEvent::Kept);
            self.synced_gen = self.sink.generated;
        } else {
            self.sink.fast_gen = self.sink.generated;
        }
        self.store.extend_from_slice(s);
        self.sink.len = (self.store.len() / self.words) as u64;
    }

    pub fn generated(&mut self) {
        self.sink.generated += 1;
    }

    pub fn overflow(&mut self) {
        self.sink.len = (self.store.len() / self.words) as u64;
        if self.sink.overflow == 0 {
            self.sink.overflow_at = self.sink.len;
        }
        self.sink.overflow += 1;
        self.activate_events();
        let before = self.sink.generated.saturating_sub(1);
        for _ in self.synced_gen..before {
            self.events.push(SinkEvent::Constrained);
        }
        self.events.push(SinkEvent::Overflow);
        self.synced_gen = self.sink.generated;
    }

    /// Records a pruned-state failure in event order (used by unit tests driving `StateBuf`
    /// directly without compiled code).
    #[cfg(test)]
    pub(crate) fn push_pruned(&mut self, code: u32) {
        self.sink.len = (self.store.len() / self.words) as u64;
        self.pruned.push(PrunedAt {
            at: self.sink.len as usize,
            overflows: self.sink.overflow,
            code,
        });
        self.activate_events();
        for _ in self.synced_gen..self.sink.generated {
            self.events.push(SinkEvent::Constrained);
        }
        self.events.push(SinkEvent::Pruned(code));
        self.synced_gen = self.sink.generated;
    }

    /// Ordered events for a non-plain call; empty when every generated successor was kept
    pub fn events(&self) -> &[SinkEvent] {
        &self.events
    }

    /// Successors generated since the last clear
    pub fn generated_count(&self) -> u64 {
        self.sink.generated
    }

    pub fn overflowed(&self) -> bool {
        self.sink.overflow != 0
    }

    /// Successors that overflowed since the last clear
    pub fn overflow_count(&self) -> u64 {
        self.sink.overflow
    }

    /// The failed checks on pruned successors since the last clear, in the order the compiled
    /// code met them; [`StateBuf::forward`] hands them on instead
    pub fn pruned(&self) -> &[PrunedAt] {
        &self.pruned
    }

    /// The states emitted before the first overflow, or None without one
    pub fn overflow_at(&self) -> Option<usize> {
        self.overflowed().then_some(self.sink.overflow_at as usize)
    }

    pub fn len(&self) -> usize {
        self.store.len() / self.words
    }

    pub fn is_empty(&self) -> bool {
        self.store.is_empty()
    }

    /// The emitted states, `words` words each
    pub fn states(&self) -> std::slice::ChunksExact<'_, u64> {
        self.store.chunks_exact(self.words)
    }

    /// Words per state in this buffer
    pub fn state_words(&self) -> usize {
        self.words
    }

    /// The emitted states' words, back to back
    pub fn words(&self) -> &[u64] {
        &self.store
    }
}

/// Flushes the kept states currently sitting in `buf.sink.states[0..len]` through `f`
///
/// # Safety
/// The compiled code wrote `len` whole states from the sink's `states`
unsafe fn flush_states(buf: &mut StateBuf, f: Forward) {
    let words = buf.words;
    if buf.sink.len != 0 {
        // SAFETY: the caller's contract
        let s =
            unsafe { std::slice::from_raw_parts(buf.sink.states, buf.sink.len as usize * words) };
        // SAFETY: `forward` set `f` from the callback it holds borrowed for the call
        unsafe { (f.each)(f.ctx, Forwarded::State(s)) };
    }
    buf.synced_gen = (buf.synced_gen + buf.sink.len).min(buf.sink.generated);
    buf.sink.len = 0;
}

unsafe extern "C" fn sync_emit_state_buf(sink: *mut Sink) {
    // SAFETY: as in grow_state_buf
    let buf = unsafe { &mut *(sink as *mut StateBuf) };
    match buf.forward {
        Some(f) => {
            // SAFETY: the compiled code wrote `len` whole states from `states`
            unsafe { flush_states(buf, f) };
            let before = buf.sink.generated.saturating_sub(1);
            for _ in buf.synced_gen..before {
                // SAFETY: `forward` set `f` from the callback it holds borrowed for the call
                unsafe { (f.each)(f.ctx, Forwarded::Constrained) };
            }
            buf.synced_gen = before;
            // the Emit that called us is about to write the state for `generated`
            buf.sink.fast_gen = buf.sink.generated;
        }
        None => {
            buf.activate_events();
            let before = buf.sink.generated.saturating_sub(1);
            for _ in buf.synced_gen..before {
                buf.events.push(SinkEvent::Constrained);
            }
            buf.events.push(SinkEvent::Kept);
            buf.synced_gen = buf.sink.generated;
        }
    }
}

unsafe extern "C" fn overflow_state_buf(sink: *mut Sink) {
    // SAFETY: as in grow_state_buf
    let buf = unsafe { &mut *(sink as *mut StateBuf) };
    if buf.sink.overflow == 0 {
        buf.sink.overflow_at = buf.sink.len;
    }
    buf.sink.overflow += 1;
    match buf.forward {
        Some(f) => {
            // SAFETY: the compiled code wrote `len` whole states from `states`
            unsafe { flush_states(buf, f) };
            let before = buf.sink.generated.saturating_sub(1);
            for _ in buf.synced_gen..before {
                // SAFETY: `forward` set `f` from the callback it holds borrowed for the call
                unsafe { (f.each)(f.ctx, Forwarded::Constrained) };
            }
            buf.synced_gen = buf.sink.generated;
            buf.sink.fast_gen = buf.sink.generated;
            // SAFETY: as above
            unsafe { (f.each)(f.ctx, Forwarded::Overflow) };
        }
        None => {
            buf.activate_events();
            let before = buf.sink.generated.saturating_sub(1);
            for _ in buf.synced_gen..before {
                buf.events.push(SinkEvent::Constrained);
            }
            buf.events.push(SinkEvent::Overflow);
            buf.synced_gen = buf.sink.generated;
        }
    }
}

unsafe extern "C" fn pruned_state_buf(sink: *mut Sink, code: u32) {
    // SAFETY: as in grow_state_buf
    let buf = unsafe { &mut *(sink as *mut StateBuf) };
    match buf.forward {
        Some(f) => {
            // what came before it goes first
            // SAFETY: the compiled code calls this only on the sink StateBuf::sink handed out
            unsafe { flush_states(buf, f) };
            for _ in buf.synced_gen..buf.sink.generated {
                // SAFETY: `forward` set `f` from the callback it holds borrowed for the call
                unsafe { (f.each)(f.ctx, Forwarded::Constrained) };
            }
            buf.synced_gen = buf.sink.generated;
            buf.sink.fast_gen = buf.sink.generated;
            // SAFETY: as above
            unsafe { (f.each)(f.ctx, Forwarded::Pruned(code)) };
        }
        None => {
            buf.pruned.push(PrunedAt {
                at: buf.sink.len as usize,
                overflows: buf.sink.overflow,
                code,
            });
            buf.activate_events();
            for _ in buf.synced_gen..buf.sink.generated {
                buf.events.push(SinkEvent::Constrained);
            }
            buf.events.push(SinkEvent::Pruned(code));
            buf.synced_gen = buf.sink.generated;
        }
    }
}

const CHUNK_WORDS: usize = 4 * 1024 * 1024 / size_of::<u64>();

unsafe extern "C" fn grow_state_buf(sink: *mut Sink) {
    // SAFETY: the sink is the first field of a repr(C) StateBuf, and compiled code calls grow
    // only on the sink StateBuf::sink handed out
    let buf = unsafe { &mut *(sink as *mut StateBuf) };
    let words = buf.words;
    // runtime effects need immediate delivery. Pure walks amortize callbacks
    // over a bounded chunk, including when the next write would fill a new row
    if let Some(f) = buf.forward
        && (buf.sink.len < buf.sink.cap || buf.store.capacity() + words > CHUNK_WORDS)
    {
        // SAFETY: the compiled code wrote `len` whole states from `states`
        unsafe { flush_states(buf, f) };
        buf.sink.fast_gen = buf.sink.generated;
        return;
    }
    unsafe { buf.store.set_len(buf.sink.len as usize * words) };
    let want = buf.store.len().max(words * 64);
    if buf.forward.is_some() {
        buf.store
            .reserve_exact(want.min(CHUNK_WORDS - buf.store.len()));
    } else {
        buf.store.reserve(want);
    }
    buf.sync();
}

/// `successors(s, sink)`
pub type SuccessorsFn = unsafe extern "C" fn(*const u64, *mut Sink) -> u32;
/// `invariants_hold(ctx, s)`. `ctx` is ignored: it is there so the code itself is the model
/// ABI's table entry, with no call in between
pub type InvariantsFn = unsafe extern "C" fn(*mut c_void, *const u64) -> u32;
/// `fingerprint(ctx, s)`, `ctx` ignored as [`InvariantsFn`]'s
pub type FingerprintFn = unsafe extern "C" fn(*mut c_void, *const u64) -> u64;
/// `invariant_failed(ctx, s, k)`, `ctx` ignored as [`InvariantsFn`]'s
pub type InvariantFailedFn = unsafe extern "C" fn(*mut c_void, *const u64, u32) -> u32;

/// The compiled entry points, for a host's function table
///
/// Each takes a pointer to one state's `words` words, which must not alias the sink's buffer.
/// They stay valid while the [`CompiledModel`] that gave them lives
#[derive(Clone, Copy, Debug)]
pub struct EntryPoints {
    pub successors: SuccessorsFn,
    pub invariants_hold: InvariantsFn,
    pub fingerprint: FingerprintFn,
    /// For a model that has `fingerprint_hi`, which a `--fp128` run pairs with `fingerprint`
    pub fingerprint_hi: Option<FingerprintFn>,
    /// Optional `invariant_failed(ctx, s, k)` entry point for checking one invariant at a time
    pub invariant_failed: Option<InvariantFailedFn>,
    /// For a model that calls the checker's runtime
    pub rt_start: Option<RtStartFn>,
}

/// What a compiled image may be used for, which its `.wscode` file records and a load checks
///
/// A verdict image ([`ModelImage`], [`CompiledModel`]) kept every check TLC makes, the checks on
/// states a CONSTRAINT or ACTION_CONSTRAINT prunes included, so a search over it may report
/// TLC's verdict. A probe image ([`ProbeImage`], [`CompiledProbe`]) may have left those checks
/// out: it counts states ([`bfs::count`]) and never reaches [`bfs::search`] or a verdict
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ImagePurpose {
    /// Compiled from a [`VerifiedModule`], for a search that reports a verdict
    Verdict,
    /// Compiled from a [`ProbeModule`], for counting states only
    Probe,
}

impl ImagePurpose {
    /// The byte a `.wscode` header records the purpose as
    pub(crate) const fn tag(self) -> u8 {
        match self {
            Self::Verdict => 1,
            Self::Probe => 2,
        }
    }

    /// The purpose a `.wscode` header byte records, none for a byte no purpose writes
    pub(crate) const fn from_tag(tag: u8) -> Option<Self> {
        match tag {
            1 => Some(Self::Verdict),
            2 => Some(Self::Probe),
            _ => None,
        }
    }
}

impl fmt::Display for ImagePurpose {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Verdict => "a verdict model",
            Self::Probe => "a probe",
        })
    }
}

/// Loaded code and its entry points, shared by both purposes and reachable from neither's
/// public API except through the purpose's own methods
struct LoadedCode {
    code: Code,
    entry: EntryPoints,
    meta: Meta,
    compile_time: Duration,
}

impl LoadedCode {
    fn words(&self) -> usize {
        self.meta.words as usize
    }

    fn successors(&self, s: &[u64], out: &mut StateBuf) -> u32 {
        assert_eq!(s.len(), self.words(), "a state of the model's width");
        assert_eq!(out.words, self.words(), "a buffer of the model's width");
        let sink = out.sink();
        // SAFETY: `s` holds one state and is not `out`'s buffer, and the code keeps the Sink
        // contract
        unsafe {
            let n = (self.entry.successors)(s.as_ptr(), sink);
            out.finish();
            n
        }
    }

    fn invariants_hold(&self, s: &[u64]) -> u32 {
        assert_eq!(s.len(), self.words(), "a state of the model's width");
        // SAFETY: `s` holds one state
        unsafe { (self.entry.invariants_hold)(std::ptr::null_mut(), s.as_ptr()) }
    }

    fn fingerprint(&self, s: &[u64]) -> u64 {
        assert_eq!(s.len(), self.words(), "a state of the model's width");
        // SAFETY: `s` holds one state
        unsafe { (self.entry.fingerprint)(std::ptr::null_mut(), s.as_ptr()) }
    }

    fn fingerprint_hi(&self, s: &[u64]) -> Option<u64> {
        assert_eq!(s.len(), self.words(), "a state of the model's width");
        // SAFETY: `s` holds one state, and the entry has `fingerprint`'s signature
        self.entry
            .fingerprint_hi
            .map(|f| unsafe { f(std::ptr::null_mut(), s.as_ptr()) })
    }

    fn invariant_failed(&self, s: &[u64], k: u32) -> Option<u32> {
        assert_eq!(s.len(), self.words(), "a state of the model's width");
        let f = self.entry.invariant_failed?;
        // SAFETY: `s` holds one state
        Some(unsafe { f(std::ptr::null_mut(), s.as_ptr(), k) })
    }
}

/// The searchable view of loaded code, private to this crate so only the purposes that may
/// search reach [`bfs`]'s walk: [`CompiledModel`] through [`bfs::search`], [`CompiledProbe`]
/// through the count-only [`bfs::count`]
pub(crate) struct Walk<'a>(&'a LoadedCode);

impl bfs::Model for Walk<'_> {
    fn words(&self) -> usize {
        self.0.words()
    }

    fn init(&self) -> &[u64] {
        &self.0.meta.init
    }

    fn init_generated(&self) -> u64 {
        self.0.meta.init_generated
    }

    fn init_stopped(&self) -> bool {
        self.0.meta.init_stop.is_some()
    }

    fn check_deadlock(&self) -> bool {
        self.0.meta.check_deadlock
    }

    fn init_pruned(&self) -> &[u32] {
        &self.0.meta.init_pruned
    }

    fn init_at(&self) -> &[u32] {
        &self.0.meta.init_at
    }

    #[inline]
    fn successors(&self, s: &[u64], out: &mut StateBuf) -> u32 {
        self.0.successors(s, out)
    }

    #[inline]
    fn invariants_hold(&self, s: &[u64]) -> u32 {
        self.0.invariants_hold(s)
    }

    #[inline]
    fn fingerprint(&self, s: &[u64]) -> u64 {
        self.0.fingerprint(s)
    }
}

/// A verdict model compiled to native code: compiled only from a [`VerifiedModule`] or loaded
/// only from a [`ModelImage`], so a search over it ([`bfs::search`]) may report TLC's verdict
pub struct CompiledModel {
    loaded: LoadedCode,
}

impl CompiledModel {
    /// Compiles `m`'s entry points for a search that reports a verdict: verification kept the
    /// checks TLC makes on the states CONSTRAINT or ACTION_CONSTRAINT prunes, without which a
    /// search on the code would pass a violation only a pruned state shows
    pub fn compile(m: &VerifiedModule) -> Result<Self, Error> {
        Self::compile_with(m, None)
    }

    /// [`Self::compile`] against the checker's runtime, which a model that calls it needs, and
    /// a new arena for a model that calls one
    pub fn compile_with(m: &VerifiedModule, runtime: Option<Runtime>) -> Result<Self, Error> {
        Self::compile_in(m, &Hosts::new(m, runtime))
    }

    /// [`Self::compile`] against `hosts`
    pub fn compile_in(m: &VerifiedModule, hosts: &Hosts) -> Result<Self, Error> {
        let start = Instant::now();
        let image = ModelImage::compile(m, hosts.runtime.is_some())?;
        let mut model = image.load_in(hosts)?;
        model.loaded.compile_time = start.elapsed();
        Ok(model)
    }

    /// u64 words per state
    pub fn words(&self) -> usize {
        self.loaded.words()
    }

    /// What the host needs besides the code: Init's states, the invariants' names, ...
    pub fn meta(&self) -> &Meta {
        &self.loaded.meta
    }

    /// The arena the code calls, for a model that has one: its handles name the values in
    /// the states the code produces
    pub fn arena(&self) -> Option<&Arc<Arena>> {
        self.loaded.code.arena()
    }

    /// The time `compile` took, Cranelift's code generation included, or
    /// [`ModelImage::load`] the image
    pub fn compile_time(&self) -> Duration {
        self.loaded.compile_time
    }

    /// The raw entry points, valid while `self` lives
    pub fn entry_points(&self) -> EntryPoints {
        let _ = &self.loaded.code;
        self.loaded.entry
    }

    /// Appends `s`'s successors that satisfy the CONSTRAINT to `out`, counting what Next
    /// generated there too; returns the successors generated (0 is a deadlock)
    pub fn successors(&self, s: &[u64], out: &mut StateBuf) -> u32 {
        self.loaded.successors(s, out)
    }

    /// 0 when every invariant holds in `s`, else the code of the first that fails
    pub fn invariants_hold(&self, s: &[u64]) -> u32 {
        self.loaded.invariants_hold(s)
    }

    pub fn fingerprint(&self, s: &[u64]) -> u64 {
        self.loaded.fingerprint(s)
    }

    /// The model's second hash of `s`, or None for a model without `fingerprint_hi`
    pub fn fingerprint_hi(&self, s: &[u64]) -> Option<u64> {
        self.loaded.fingerprint_hi(s)
    }

    /// The code of the invariant at the 1-based index `k` alone, 0 when it holds; `None` when
    /// the image omits `invariant_failed` (see [`EntryPoints::invariant_failed`])
    pub fn invariant_failed(&self, s: &[u64], k: u32) -> Option<u32> {
        self.loaded.invariant_failed(s, k)
    }
}

impl bfs::Model for CompiledModel {
    fn words(&self) -> usize {
        self.words()
    }

    fn init(&self) -> &[u64] {
        &self.loaded.meta.init
    }

    fn init_generated(&self) -> u64 {
        self.loaded.meta.init_generated
    }

    fn init_stopped(&self) -> bool {
        self.loaded.meta.init_stop.is_some()
    }

    fn check_deadlock(&self) -> bool {
        self.loaded.meta.check_deadlock
    }

    fn init_pruned(&self) -> &[u32] {
        &self.loaded.meta.init_pruned
    }

    fn init_at(&self) -> &[u32] {
        &self.loaded.meta.init_at
    }

    #[inline]
    fn successors(&self, s: &[u64], out: &mut StateBuf) -> u32 {
        self.loaded.successors(s, out)
    }

    #[inline]
    fn invariants_hold(&self, s: &[u64]) -> u32 {
        self.loaded.invariants_hold(s)
    }

    #[inline]
    fn fingerprint(&self, s: &[u64]) -> u64 {
        self.loaded.fingerprint(s)
    }
}

/// A probe compiled to native code: compiled only from a [`ProbeModule`] or loaded only from a
/// [`ProbeImage`], which may have left out the checks TLC makes on pruned states
///
/// It has no [`bfs::Model`] and no raw entry-point table, so it never enters [`bfs::search`] or
/// a host's verdict search; [`bfs::count`] counts its states and says only whether that count
/// ran to the end. Its per-state entry points compare its code with another compilation's
pub struct CompiledProbe {
    loaded: LoadedCode,
}

impl CompiledProbe {
    /// Compiles the probe `m` with no runtime and a new arena for a model that calls one. A
    /// probe performs no effect, so a model that calls the checker's runtime is refused
    pub fn compile(m: &ProbeModule) -> Result<Self, Error> {
        let start = Instant::now();
        let image = ProbeImage::compile(m)?;
        let mut probe = image.load()?;
        probe.loaded.compile_time = start.elapsed();
        Ok(probe)
    }

    /// u64 words per state
    pub fn words(&self) -> usize {
        self.loaded.words()
    }

    /// What the host needs besides the code
    pub fn meta(&self) -> &Meta {
        &self.loaded.meta
    }

    /// The time `compile` took, or [`ProbeImage::load`] the image
    pub fn compile_time(&self) -> Duration {
        self.loaded.compile_time
    }

    /// Appends `s`'s successors that satisfy the CONSTRAINT to `out`, as
    /// [`CompiledModel::successors`]
    pub fn successors(&self, s: &[u64], out: &mut StateBuf) -> u32 {
        self.loaded.successors(s, out)
    }

    /// As [`CompiledModel::invariants_hold`], for comparing one state's code with another
    /// compilation's
    pub fn invariants_hold(&self, s: &[u64]) -> u32 {
        self.loaded.invariants_hold(s)
    }

    /// As [`CompiledModel::fingerprint`]
    pub fn fingerprint(&self, s: &[u64]) -> u64 {
        self.loaded.fingerprint(s)
    }

    /// As [`CompiledModel::fingerprint_hi`]
    pub fn fingerprint_hi(&self, s: &[u64]) -> Option<u64> {
        self.loaded.fingerprint_hi(s)
    }

    /// As [`CompiledModel::invariant_failed`]
    pub fn invariant_failed(&self, s: &[u64], k: u32) -> Option<u32> {
        self.loaded.invariant_failed(s, k)
    }

    pub(crate) fn walk(&self) -> Walk<'_> {
        Walk(&self.loaded)
    }
}

/// Relocatable code and what loading it needs, shared by both purposes' images
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct ImageParts {
    pub image: Image,
    /// Optional compiled trace walks persisted alongside verdict models that run ordered walks
    pub traced: Option<TracedImage>,
    pub meta: Meta,
    /// Whether the image has `invariant_failed`
    pub one_by_one: bool,
    /// What the model's arena starts from, for a model whose code calls one
    pub intern: Option<Intern>,
    /// Deterministic SHA-256 digest of the unoptimized module's IR contents
    pub module_digest: String,
}

impl ImageParts {
    fn compile(m: &Module, runtime: bool) -> Result<Self, Error> {
        Self::compile_with(m, runtime, Image::compile)
    }

    fn compile_with(
        m: &Module,
        runtime: bool,
        compile: impl FnOnce(&Module, &[Export<'_>], bool) -> Result<Image, Error>,
    ) -> Result<Self, Error> {
        check_entry_points(m)?;
        let module_digest =
            warpspec_lir::wire::module_digest(m).map_err(|reason| Error::new("module", reason))?;
        let mut exports = vec![
            Export::plain("successors"),
            Export::abi("invariants_hold"),
            Export::abi("fingerprint"),
        ];
        if m.meta.runtime {
            exports.push(Export::plain("rt_start"));
        }
        // a model generated before the second hash existed has none, and runs no --fp128
        if m.func("fingerprint_hi").is_some() {
            exports.push(Export::abi("fingerprint_hi"));
        }
        let one_by_one = m.func("invariant_failed").is_some();
        if one_by_one {
            exports.push(Export::abi("invariant_failed"));
        }
        // only what the entry points call is compiled, so only that is optimized
        let names: Vec<&str> = exports.iter().map(|e| e.name).collect();
        let optimized = warpspec_lir::opt::optimize_reachable(m, &names);
        let m = &optimized;
        Ok(ImageParts {
            image: compile(m, &exports, runtime)?,
            traced: None,
            meta: m.meta.clone(),
            one_by_one,
            intern: m.intern.clone(),
            module_digest,
        })
    }

    fn hosts(&self, runtime: Option<Runtime>) -> Hosts {
        Hosts {
            runtime,
            arena: self.intern.as_ref().map(Arena::new),
        }
    }

    fn load_in(&self, hosts: &Hosts) -> Result<LoadedCode, Error> {
        let start = Instant::now();
        if self.intern.is_some() && hosts.arena.is_none() {
            return Err(Error::new(
                "module",
                "the model calls its interned-value arena, and was loaded without one",
            ));
        }
        let jit = self.image.load(hosts)?;
        let ptr = |n: &str| jit.ptr(n);
        let (succ, inv, fp) = (
            ptr("successors")?,
            ptr("invariants_hold")?,
            ptr("fingerprint")?,
        );
        let failed = self
            .one_by_one
            .then(|| ptr("invariant_failed"))
            .transpose()?;
        let rt_start = self.meta.runtime.then(|| ptr("rt_start")).transpose()?;
        // exported exactly when the model has it, which an older model does not
        let fp_hi = ptr("fingerprint_hi").ok();
        // SAFETY: check_entry_points fixed these signatures, rt_start's included, which the
        // image compiled them with; an image read back from disk is one whose reader vouched
        // it is this build's (`wscode::Artifact::decode`)
        let entry = unsafe {
            EntryPoints {
                successors: std::mem::transmute::<*const u8, SuccessorsFn>(succ),
                invariants_hold: std::mem::transmute::<*const u8, InvariantsFn>(inv),
                fingerprint: std::mem::transmute::<*const u8, FingerprintFn>(fp),
                fingerprint_hi: fp_hi.map(|f| std::mem::transmute::<*const u8, FingerprintFn>(f)),
                invariant_failed: failed
                    .map(|f| std::mem::transmute::<*const u8, InvariantFailedFn>(f)),
                rt_start: rt_start.map(|f| std::mem::transmute::<*const u8, RtStartFn>(f)),
            }
        };
        Ok(LoadedCode {
            code: jit.code,
            entry,
            meta: self.meta.clone(),
            compile_time: start.elapsed(),
        })
    }
}

/// A verdict model compiled to relocatable native code and not yet loaded: what
/// [`CompiledModel`] loads, and what [`wscode`] keeps on disk for another process to load
#[derive(Clone, Debug, PartialEq)]
pub struct ModelImage {
    parts: ImageParts,
}

impl ModelImage {
    /// [`CompiledModel::compile`]'s compilation, against the checker's runtime when `runtime`
    /// is set, which a model that calls it needs and must then be loaded with
    pub fn compile(m: &VerifiedModule, runtime: bool) -> Result<Self, Error> {
        Ok(ModelImage {
            parts: ImageParts::compile(m, runtime)?,
        })
    }

    /// As [`Self::compile`], also compiling the model's trace walks when the module defines slot
    /// functions so warm runs that use ordered walks skip recompilation
    pub fn compile_with_traced(m: &VerifiedModule, runtime: bool) -> Result<Self, Error> {
        let mut parts = ImageParts::compile(m, runtime)?;
        if m.shape().is_some() {
            parts.traced = Some(TracedImage::compile(m, runtime)?);
        }
        Ok(ModelImage { parts })
    }

    /// Whether this image carries precompiled trace walks
    pub fn has_traced(&self) -> bool {
        self.parts.traced.is_some()
    }

    /// Attaches lazily compiled trace walks to this model image so the combined artifact can be
    /// persisted in `.wscode` without recompiling the search entry points; rejects trace walks
    /// compiled for a different state width, runtime requirement, or module digest
    pub fn with_traced(mut self, traced: TracedImage) -> Result<Self, Error> {
        if traced.words() != self.parts.meta.words {
            return Err(Error::new(
                "module",
                "a traced image of another state width",
            ));
        }
        if traced.runtime() != self.parts.meta.runtime {
            return Err(Error::new(
                "module",
                "a traced image with a different runtime requirement",
            ));
        }
        if traced.module_digest() != self.parts.module_digest {
            return Err(Error::new(
                "module",
                "a traced image compiled from a different module",
            ));
        }
        self.parts.traced = Some(traced);
        Ok(self)
    }

    /// Maps this image's precompiled trace walks executable against `hosts`, if present
    pub fn load_traced_in(&self, hosts: &Hosts) -> Option<Result<TracedModel, Error>> {
        self.parts.traced.as_ref().map(|t| t.load_in(hosts))
    }

    /// What a load of the image calls: `runtime`, and a new arena seeded as the model seeds
    /// its own, for a model that has one. Every compilation of the model that one search runs
    /// (its traced successors, its liveness atoms) must load against the same
    pub fn hosts(&self, runtime: Option<Runtime>) -> Hosts {
        self.parts.hosts(runtime)
    }

    /// Maps the code executable, calling `runtime`'s functions where the model calls the
    /// checker's runtime, and a new arena for a model that has one
    pub fn load(&self, runtime: Option<Runtime>) -> Result<CompiledModel, Error> {
        self.load_in(&self.hosts(runtime))
    }

    /// Maps the code executable against `hosts`
    pub fn load_in(&self, hosts: &Hosts) -> Result<CompiledModel, Error> {
        Ok(CompiledModel {
            loaded: self.parts.load_in(hosts)?,
        })
    }

    /// What the host needs besides the code, as [`CompiledModel::meta`]
    pub fn meta(&self) -> &Meta {
        &self.parts.meta
    }

    /// The bytes the code, its constants and its import table map
    pub fn code_size(&self) -> usize {
        self.parts.image.size()
    }

    pub(crate) fn parts(&self) -> &ImageParts {
        &self.parts
    }

    pub(crate) fn from_parts(parts: ImageParts) -> Self {
        ModelImage { parts }
    }
}

/// A probe compiled to relocatable native code and not yet loaded: what [`CompiledProbe`]
/// loads, and what [`wscode::ProbeArtifact`] keeps on disk. It loads only as a
/// [`CompiledProbe`], never as a [`CompiledModel`]
#[derive(Clone, Debug, PartialEq)]
pub struct ProbeImage {
    parts: ImageParts,
}

impl ProbeImage {
    /// [`CompiledProbe::compile`]'s compilation: no runtime, as a probe performs no effect,
    /// so a model that calls the checker's runtime is refused
    pub fn compile(m: &ProbeModule) -> Result<Self, Error> {
        if m.meta.runtime {
            return Err(Error::new(
                "module",
                "a probe performs no effect, and the model calls the checker's runtime",
            ));
        }
        Ok(ProbeImage {
            parts: ImageParts::compile(m, false)?,
        })
    }

    /// Maps the code executable, with a new arena for a model that has one
    pub fn load(&self) -> Result<CompiledProbe, Error> {
        Ok(CompiledProbe {
            loaded: self.parts.load_in(&self.parts.hosts(None))?,
        })
    }

    /// What the host needs besides the code
    pub fn meta(&self) -> &Meta {
        &self.parts.meta
    }

    /// The bytes the code, its constants and its import table map
    pub fn code_size(&self) -> usize {
        self.parts.image.size()
    }

    pub(crate) fn parts(&self) -> &ImageParts {
        &self.parts
    }

    pub(crate) fn from_parts(parts: ImageParts) -> Self {
        ProbeImage { parts }
    }
}

/// Checks that the entry points have the signatures [`EntryPoints`] calls them with
fn check_entry_points(m: &Module) -> Result<(), Error> {
    let state = Ty::Array(Box::new(Ty::Int(Int::U64)), m.meta.words);
    if m.meta.words == 0 {
        return Err(Error::new("module", "a model of zero-word states"));
    }
    for (name, sink, ret) in [
        ("successors", true, Int::U32),
        ("invariants_hold", false, Int::U32),
        ("fingerprint", false, Int::U64),
    ] {
        let f = m
            .func(name)
            .ok_or_else(|| Error::new(name, "the model has no such function"))?;
        let ok = f.sink == sink
            && f.ret == Ty::Int(ret)
            && matches!(f.params.as_slice(), [p] if p.pass == Pass::Ref
                && f.locals.get(p.local.0 as usize).is_some_and(|d| d.ty == state));
        if !ok {
            return Err(Error::new(
                name,
                format!(
                    "not the signature the host calls (fn(&State{}) -> {ret:?})",
                    if sink { ", sink" } else { "" }
                ),
            ));
        }
    }
    // optional, as a model generated before the second hash has none; when present it is
    // called on one state as `fingerprint` is
    if let Some(f) = m.func("fingerprint_hi") {
        let ok = !f.sink
            && f.ret == Ty::Int(Int::U64)
            && matches!(f.params.as_slice(), [p] if p.pass == Pass::Ref
                && f.locals.get(p.local.0 as usize).is_some_and(|d| d.ty == state));
        if !ok {
            return Err(Error::new(
                "fingerprint_hi",
                "not the signature the host calls (fn(&State) -> U64)",
            ));
        }
    }
    // optional, as a module the generator did not write may lack it
    if let Some(f) = m.func("invariant_failed") {
        let ok = !f.sink
            && f.ret == Ty::Int(Int::U32)
            && matches!(f.params.as_slice(), [s, k] if s.pass == Pass::Ref
                && f.locals.get(s.local.0 as usize).is_some_and(|d| d.ty == state)
                && k.pass == Pass::Value
                && f.locals.get(k.local.0 as usize).is_some_and(|d| d.ty == Ty::Int(Int::U32)));
        if !ok {
            return Err(Error::new(
                "invariant_failed",
                "not the signature the host calls (fn(&State, U32) -> U32)",
            ));
        }
    }
    if m.meta.runtime {
        let f = m
            .func("rt_start")
            .ok_or_else(|| Error::new("rt_start", "the model has no such function"))?;
        if f.sink || !f.params.is_empty() || f.ret != Ty::Int(Int::U64) {
            return Err(Error::new(
                "rt_start",
                "not the signature the host calls (fn() -> U64)",
            ));
        }
    }
    Ok(())
}

/// Compiles the functions `exports` of `m` and loads them against `hosts`
pub(crate) fn jit(m: &Module, exports: &[&str], hosts: &Hosts) -> Result<Loaded, Error> {
    let exports: Vec<Export<'_>> = exports.iter().map(|&n| Export::plain(n)).collect();
    Image::compile(m, &exports, hosts.runtime.is_some())?.load(hosts)
}

/// The native signature of an exported function, after an ignored context pointer when `ctx`
pub(crate) fn signature(f: &Func, call_conv: CallConv, ctx: bool) -> Result<Signature, String> {
    let mut sig = Signature::new(call_conv);
    if ctx {
        sig.params.push(AbiParam::new(types::I64));
    }
    for p in &f.params {
        let ty = &f
            .locals
            .get(p.local.0 as usize)
            .ok_or_else(|| format!("parameter local {} undeclared", p.local.0))?
            .ty;
        let t = match p.pass {
            Pass::Value => lower::scalar_type(ty)
                .ok_or_else(|| format!("an exported function's parameter of type {ty:?}"))?,
            Pass::Ref | Pass::RefMut => types::I64,
        };
        sig.params.push(AbiParam::new(t));
    }
    if f.sink {
        sig.params.push(AbiParam::new(types::I64));
    }
    match &f.ret {
        Ty::Unit => {}
        t => {
            let t = lower::scalar_type(t)
                .ok_or_else(|| format!("an exported function's return of type {t:?}"))?;
            sig.returns.push(AbiParam::new(t));
        }
    }
    Ok(sig)
}

/// Writes `v`, of type `t`, at `off` in `out`, little-endian as on every supported host
pub(crate) fn write_const(v: &ConstVal, t: &Ty, out: &mut [u8], off: u32) -> Result<(), String> {
    match (v, t) {
        (ConstVal::Int(x), Ty::Int(i)) => {
            let n = (i.bits() / 8) as usize;
            let o = off as usize;
            out[o..o + n].copy_from_slice(&x.to_le_bytes()[..n]);
        }
        (ConstVal::Bool(b), Ty::Bool) => out[off as usize] = u8::from(*b),
        (ConstVal::Array(vs), Ty::Array(e, n)) if vs.len() as u64 == *n => {
            let (stride, _) = lower::size_align(e)?;
            for (k, v) in vs.iter().enumerate() {
                write_const(v, e, out, off + stride * k as u32)?;
            }
        }
        (ConstVal::Tuple(vs), Ty::Tuple(ts)) if vs.len() == ts.len() => {
            for (j, (v, t)) in vs.iter().zip(ts).enumerate() {
                write_const(v, t, out, off + lower::field_offset(ts, j)?)?;
            }
        }
        _ => return Err(format!("a constant value that is not a {t:?}")),
    }
    Ok(())
}

#[doc(hidden)]
/// Compiles `exports` of `m` as standalone functions and gives their addresses, for tests that
/// compare single functions with rustc
pub fn compile_functions<P: Purpose>(
    m: &Verified<P>,
    exports: &[&str],
) -> Result<CompiledFunctions, Error> {
    let (code, ptrs) = jit(
        &warpspec_lir::opt::optimize(m),
        exports,
        &Hosts::new(m, None),
    )?
    .into_ptrs();
    Ok(CompiledFunctions { ptrs, _code: code })
}

#[doc(hidden)]
/// Functions [`compile_functions`] compiled
pub struct CompiledFunctions {
    ptrs: HashMap<String, *const u8>,
    _code: Code,
}

impl CompiledFunctions {
    /// The address of `name`, valid while `self` lives
    pub fn ptr(&self, name: &str) -> Option<*const u8> {
        self.ptrs.get(name).copied()
    }
}

// a compiled model is shared across search threads
const _: () = {
    const fn is<T: Send + Sync>() {}
    is::<CompiledModel>();
};

#[cfg(test)]
mod tests {
    use super::{CHUNK_WORDS, Forwarded, Sink, StateBuf};

    /// One successor Next generates, as code compiled with a runtime counts it
    ///
    /// # Safety
    /// `sink` is the one [`StateBuf::forward`] handed `run`
    unsafe fn generated(sink: *mut Sink) {
        unsafe { (*sink).generated += 1 };
    }

    /// One kept successor, as code compiled with a runtime emits it: the ordered check, the
    /// write, then `grow` to hand it on
    ///
    /// # Safety
    /// As for [`generated`]
    unsafe fn emit(sink: *mut Sink, word: u64) {
        unsafe {
            if (*sink).generated != (*sink).fast_gen.wrapping_add(1) {
                ((*sink).sync_emit)(sink);
            } else {
                (*sink).fast_gen = (*sink).generated;
            }
            if (*sink).len == (*sink).cap {
                ((*sink).grow)(sink);
            }
            let len = (*sink).len as usize;
            *(*sink).states.add(len) = word;
            (*sink).len += 1;
            ((*sink).grow)(sink);
        }
    }

    /// Forwards what `run` does to a one-word buffer, as kept words and `None` for each
    /// constrained successor
    fn forwarded(run: impl FnOnce(*mut Sink)) -> Vec<Option<u64>> {
        let mut buf = StateBuf::new(1);
        let mut got = Vec::new();
        let mut each = |x: Forwarded<'_>| match x {
            Forwarded::State(s) => got.push(Some(s[0])),
            Forwarded::Constrained => got.push(None),
            Forwarded::Overflow | Forwarded::Pruned(_) => panic!("no overflow or failed check"),
        };
        // SAFETY: `run` keeps the sink contract
        unsafe { buf.forward(&mut each, run) };
        got
    }

    #[test]
    fn forwarding_drains_full_chunks_and_preserves_event_order() {
        let mut buf = StateBuf::new(1);
        let mut events = Vec::new();
        let mut each = |event: Forwarded<'_>| match event {
            Forwarded::State(words) => events.push((words.len(), words[0], words[words.len() - 1])),
            Forwarded::Constrained => events.push((0, 0, 0)),
            _ => panic!("unexpected event"),
        };
        // SAFETY: each write follows the compiled sink contract, including a fresh
        // length after growth and a sync for the constrained candidate
        unsafe {
            buf.forward_chunks(&mut each, |s| {
                for word in 0..=CHUNK_WORDS * 2 {
                    generated(s);
                    (*s).fast_gen = (*s).generated;
                    if (*s).len == (*s).cap {
                        ((*s).grow)(s);
                    }
                    *(*s).states.add((*s).len as usize) = word as u64;
                    (*s).len += 1;
                }
                generated(s);
                generated(s);
                emit(s, 7);
            });
        }
        let n = CHUNK_WORDS as u64;
        assert_eq!(
            events,
            [
                (CHUNK_WORDS, 0, n - 1),
                (CHUNK_WORDS, n, 2 * n - 1),
                (1, 2 * n, 2 * n),
                (0, 0, 0),
                (1, 7, 7)
            ]
        );
        assert_eq!(buf.generated_count(), 2 * n + 3);
        assert_eq!(buf.store.capacity(), CHUNK_WORDS);
        assert!(buf.is_empty());
    }

    #[test]
    fn a_trailing_constrained_successor_is_handed_on() {
        // SAFETY: each closure only drives the sink `forward` hands it
        let only = forwarded(|s| unsafe { generated(s) });
        assert_eq!(only, [None]);
        let after = forwarded(|s| unsafe {
            generated(s);
            emit(s, 7);
            generated(s);
        });
        assert_eq!(after, [Some(7), None]);
        let between = forwarded(|s| unsafe {
            generated(s);
            emit(s, 1);
            generated(s);
            generated(s);
            emit(s, 3);
            generated(s);
        });
        assert_eq!(between, [Some(1), None, Some(3), None]);
    }

    #[test]
    fn forward_clears_callback_on_unwind_and_clear() {
        let mut buf = StateBuf::new(1);
        let mut seen = 0usize;
        let unwind = {
            let mut each = |x: Forwarded<'_>| {
                if matches!(x, Forwarded::Overflow) {
                    seen += 1;
                }
            };
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                // SAFETY: the closure drives `sink` per the sink contract, then unwinds
                unsafe {
                    buf.forward(&mut each, |sink| {
                        generated(sink);
                        ((*sink).on_overflow)(sink);
                        panic!("boom");
                    });
                }
            }))
        };
        assert!(unwind.is_err());
        assert_eq!(seen, 1);
        assert!(buf.forward.is_none());

        // Reusing the buffer immediately after an unwind must not reach the dropped callback
        let sink = buf.sink();
        // SAFETY: `sink` belongs to `buf`, and `forward` was cleared on unwind
        unsafe {
            generated(sink);
            ((*sink).on_overflow)(sink);
        }
        assert_eq!(seen, 1);
        assert_eq!(buf.overflow_count(), 2);

        // `clear()` must also drop any installed forwarding callback
        let mut dummy = |_: Forwarded<'_>| panic!("cleared callback must not run");
        unsafe fn call_dummy(ctx: *mut std::ffi::c_void, x: Forwarded<'_>) {
            // SAFETY: only reachable if `clear()` failed to reset `forward`
            unsafe { (*ctx.cast::<&mut dyn FnMut(Forwarded<'_>)>())(x) }
        }
        let mut cb: &mut dyn FnMut(Forwarded<'_>) = &mut dummy;
        buf.forward = Some(super::Forward {
            ctx: std::ptr::from_mut(&mut cb).cast(),
            each: call_dummy,
        });
        buf.clear();
        assert!(buf.forward.is_none());
        let sink = buf.sink();
        // SAFETY: `sink` belongs to `buf` and `forward` is `None`
        unsafe {
            generated(sink);
            ((*sink).on_overflow)(sink);
        }
        assert_eq!(buf.overflow_count(), 1);
        assert_eq!(buf.events(), &[super::SinkEvent::Overflow]);
    }
}
