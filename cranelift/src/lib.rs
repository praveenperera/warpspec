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
//! - `invariant_failed(s: *const u64, k: u32) -> u32`, for a model without the checker's
//!   runtime, is the `invariants_hold` code of the invariant at the 1-based index `k` alone, so
//!   a host can report every invariant a state violates, as TLC's `-continue` does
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
//! counts, the reference the tests and the benchmark (`examples/bench.rs`) run

use std::collections::HashMap;
use std::ffi::c_void;
use std::fmt;
use std::sync::Arc;
use std::time::{Duration, Instant};

use cranelift_codegen::ir::{AbiParam, Signature, types};
use cranelift_codegen::isa::CallConv;
use warpspec_lir::ir::{ConstVal, Func, HostFn, Int, Intern, Meta, Module, Pass, Ty};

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

/// Whether this process may map compiled code executable, as loading any model needs: an error
/// naming why not, so a caller can choose another backend before it compiles anything
pub fn can_run_code() -> Result<(), Error> {
    exec::probe().map_err(|e| Error::new("module", format!("map compiled code executable: {e}")))
}
pub use intern::Arena;
pub use live::{LiveImage, LiveModel, LiveStateFn, LiveStepFaultFn, LiveStepFn};
pub use traced::{FirstFailure, TracedModel};

/// The addresses of the checker's runtime functions, in [`HostFn::ALL`]'s order, which compiled
/// code calls
#[derive(Clone, Copy, Debug)]
pub struct Runtime([usize; HostFn::ALL.len()]);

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
/// `states`). Code compiled with a [`Runtime`] also calls `grow` after each append, and reads
/// `len` again after each call, so its `grow` may take the states out and set `len` to 0. It
/// adds one to `generated` per successor Next generates, and one to `overflow` per successor
/// whose value leaves the range its encoding holds, setting `overflow_at` to `len` and
/// `overflow_gen` to `generated` at the first of those, so a host can place it among the states
/// and among the successors the CONSTRAINT pruned before it. It calls `pruned` with the code of each
/// failed check on a successor the CONSTRAINT or ACTION_CONSTRAINT pruned, which only code
/// lowered with its pruned checks reports. Code compiled to place its successors
/// ([`PlacedSuccessors`], and any model with a [`Runtime`]) writes, with each state it appends,
/// `generated`, which counts that state, at `gen_at + len`, so a host can place the successors
/// the CONSTRAINT pruned among the kept ones; `gen_at` has room for `cap` counts. The plain
/// `successors` entry of a model without a runtime leaves it alone, so a search that only
/// counts the pruned successors makes no such store. [`StateBuf`] is a safe owner of one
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
    pub gen_at: *mut u64,
    /// The successors generated up to the first overflow, its own included; meaningful once
    /// `overflow` is nonzero
    pub overflow_gen: u64,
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
    pub const GEN_AT: i32 = 64;
    pub const OVERFLOW_GEN: i32 = 72;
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
    assert!(std::mem::offset_of!(Sink, gen_at) == sink_layout::GEN_AT as usize);
    assert!(std::mem::offset_of!(Sink, overflow_gen) == sink_layout::OVERFLOW_GEN as usize);
};

/// A growable buffer of states behind a [`Sink`], for one `successors` call at a time
#[repr(C)]
pub struct StateBuf {
    // first, so `grow` can reach the buffer from the sink pointer the compiled code passes
    sink: Sink,
    words: usize,
    store: Vec<u64>,
    /// Each state's place among the successors Next generated, counted from 1, when the code
    /// that ran records them ([`StateBuf::set_placing`]); empty otherwise
    gens: Vec<u64>,
    /// Whether the code the owner runs on the sink records each state's place
    placing: bool,
    /// Where `grow` hands what it takes out, during [`StateBuf::forward`]
    forward: Option<Forward>,
    /// The overflows `forward` has handed on
    forwarded_overflows: u64,
    /// The successors `forward` has handed on as generated: kept, overflowed or pruned
    forwarded_generated: u64,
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
    /// The successors generated before it, its own slot's included
    pub generated: u64,
    /// The failure's code, as `Sink::pruned` takes it
    pub code: u32,
}

/// What [`StateBuf::forward`] hands on, in the order the compiled code met it
#[derive(Clone, Copy, Debug)]
pub enum Forwarded<'a> {
    /// A successor whose value left the range its encoding holds
    Overflow,
    /// A successor the CONSTRAINT kept
    State(&'a [u64]),
    /// A successor the CONSTRAINT or ACTION_CONSTRAINT pruned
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
        let mut gens = Vec::with_capacity(64);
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
                gen_at: gens.as_mut_ptr(),
                overflow_gen: 0,
            },
            words,
            store,
            gens,
            placing: true,
            forward: None,
            forwarded_overflows: 0,
            forwarded_generated: 0,
            pruned: Vec::new(),
        }
    }

    /// Empties the buffer and its counts
    pub fn clear(&mut self) {
        self.store.clear();
        self.gens.clear();
        self.sync();
        self.sink.generated = 0;
        self.sink.overflow = 0;
        self.sink.overflow_at = 0;
        self.sink.overflow_gen = 0;
        self.pruned.clear();
    }

    /// Says whether the code the owner runs on the sink next records each kept state's place
    /// among the successors Next generated ([`StateBuf::generated_at`]): a [`PlacedSuccessors`]
    /// entry, or any entry of a model with a [`Runtime`], does; a plain `successors` entry
    /// does not. A buffer assumes it does until told otherwise, and [`StateBuf::push`], the
    /// Rust sink's append, records the place itself
    pub fn set_placing(&mut self, on: bool) {
        self.placing = on;
    }

    /// Whether the buffer holds each kept state's place
    pub fn placing(&self) -> bool {
        self.placing
    }

    /// Points the sink at the store as it is now
    fn sync(&mut self) {
        self.sink.states = self.store.as_mut_ptr();
        self.sink.gen_at = self.gens.as_mut_ptr();
        self.sink.len = (self.store.len() / self.words) as u64;
        let room = self.store.capacity() / self.words;
        // the places bound the room only for code that records them
        self.sink.cap = if self.placing {
            room.min(self.gens.capacity())
        } else {
            room
        } as u64;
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
        // the compiled code wrote `len` whole states below `cap`, and their counts when placing
        unsafe {
            self.store.set_len(self.sink.len as usize * self.words);
            self.gens.set_len(if self.placing() {
                self.sink.len as usize
            } else {
                0
            });
        }
    }

    /// Runs `run` on an empty buffer's sink, handing `each` every state the compiled code
    /// appends, every overflow it meets and every successor the CONSTRAINT prunes, in order,
    /// as soon as a model compiled with a [`Runtime`] has appended the state after it, and the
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
        /// # Safety
        /// `ctx` is the `F` `forward` borrowed
        unsafe fn call<F: FnMut(Forwarded<'_>)>(ctx: *mut std::ffi::c_void, x: Forwarded<'_>) {
            // SAFETY: the caller's contract
            unsafe { (*ctx.cast::<F>())(x) }
        }
        // the states are handed on among the pruned successors by their places, which code
        // compiled with a runtime records
        debug_assert!(
            self.placing,
            "forward runs code that records each state's place"
        );
        self.clear();
        self.forwarded_overflows = 0;
        self.forwarded_generated = 0;
        self.forward = Some(Forward {
            ctx: std::ptr::from_mut(each).cast(),
            each: call::<F>,
        });
        run(self.sink());
        self.forward = None;
        // SAFETY: the caller's contract
        unsafe { self.finish() };
        // code compiled without a runtime hands nothing on during the call, so its first
        // overflow goes where it met it among the states and the pruned successors
        let pending = self.sink.overflow - self.forwarded_overflows;
        let at = match pending {
            0 => usize::MAX,
            _ => (self.sink.overflow_at as usize).min(self.len()),
        };
        let first = self.forwarded_overflows == 0;
        let mut counted = self.forwarded_generated;
        let gen_first = self.sink.overflow_gen;
        let overflows = |each: &mut F, counted: &mut u64| {
            if first {
                constrained_until(each, counted, gen_first.saturating_sub(1));
            }
            for _ in 0..pending {
                *counted += 1;
                each(Forwarded::Overflow);
            }
        };
        for (i, (s, &g)) in self
            .store
            .chunks_exact(self.words)
            .zip(&self.gens)
            .enumerate()
        {
            if i == at {
                overflows(each, &mut counted);
            }
            constrained_until(each, &mut counted, g.saturating_sub(1));
            counted += 1;
            each(Forwarded::State(s));
        }
        if at == self.len() {
            overflows(each, &mut counted);
        }
        // the successors pruned after the last event
        constrained_until(each, &mut counted, self.sink.generated);
        self.forwarded_overflows = self.sink.overflow;
        self.forwarded_generated = counted;
        self.store.clear();
        self.gens.clear();
    }

    /// Appends one state, as a Rust sink does
    pub fn push(&mut self, s: &[u64]) {
        debug_assert_eq!(s.len(), self.words);
        self.store.extend_from_slice(s);
        if self.placing() {
            self.gens.push(self.sink.generated);
        }
    }

    pub fn generated(&mut self) {
        self.sink.generated += 1;
    }

    pub fn overflow(&mut self) {
        if self.sink.overflow == 0 {
            self.sink.overflow_at = self.len() as u64;
            self.sink.overflow_gen = self.sink.generated;
        }
        self.sink.overflow += 1;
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

    /// The successors generated up to the first overflow, its own included, or None without
    /// one: its place among every successor Next generated, kept or pruned, counted from 1
    pub fn overflow_generated(&self) -> Option<u64> {
        self.overflowed().then_some(self.sink.overflow_gen)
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

    /// The emitted states' words, back to back
    pub fn words(&self) -> &[u64] {
        &self.store
    }

    /// Each emitted state's place among the successors Next generated, counted from 1, or None
    /// when the buffer does not record them ([`StateBuf::set_placing`])
    pub fn generated_at(&self) -> Option<&[u64]> {
        self.placing().then_some(&self.gens[..])
    }
}

unsafe extern "C" fn pruned_state_buf(sink: *mut Sink, code: u32) {
    // SAFETY: as in grow_state_buf
    let buf = unsafe { &mut *(sink as *mut StateBuf) };
    match buf.forward {
        Some(f) => {
            // what came before it goes first, its own slot's pruned successors included
            // SAFETY: the compiled code calls this only on the sink StateBuf::sink handed out
            unsafe { hand_on(buf, f) };
            // SAFETY: as below
            unsafe { hand_on_constrained(buf, f, buf.sink.generated) };
            // SAFETY: `forward` set `f` from the callback it holds borrowed for the call
            unsafe { (f.each)(f.ctx, Forwarded::Pruned(code)) };
        }
        None => buf.pruned.push(PrunedAt {
            at: buf.sink.len as usize,
            overflows: buf.sink.overflow,
            generated: buf.sink.generated,
            code,
        }),
    }
}

/// Hands on, through `f`, the overflows and states the compiled code met since the last time,
/// leaving the sink's buffer empty
///
/// # Safety
/// The compiled code wrote `len` whole states from the sink's `states`
unsafe fn hand_on(buf: &mut StateBuf, f: Forward) {
    let words = buf.words;
    // every state before this call was handed on, so the overflows since came before the
    // states appended since; the first comes after the successors pruned before it
    if buf.forwarded_overflows == 0 && buf.sink.overflow != 0 {
        // SAFETY: the caller's contract
        unsafe { hand_on_constrained(buf, f, buf.sink.overflow_gen.saturating_sub(1)) };
    }
    for _ in buf.forwarded_overflows..buf.sink.overflow {
        buf.forwarded_generated += 1;
        // SAFETY: `forward` set `f` from the callback it holds borrowed for the call
        unsafe { (f.each)(f.ctx, Forwarded::Overflow) };
    }
    buf.forwarded_overflows = buf.sink.overflow;
    for k in 0..buf.sink.len as usize {
        // SAFETY: the compiled code wrote each appended state's count at `gen_at`
        let g = unsafe { *buf.sink.gen_at.add(k) };
        // SAFETY: the caller's contract
        unsafe { hand_on_constrained(buf, f, g.saturating_sub(1)) };
        // SAFETY: the caller's contract
        let s = unsafe { std::slice::from_raw_parts(buf.sink.states.add(k * words), words) };
        buf.forwarded_generated += 1;
        // SAFETY: as above
        unsafe { (f.each)(f.ctx, Forwarded::State(s)) };
    }
    buf.sink.len = 0;
}

/// Hands on, through `f`, a [`Forwarded::Constrained`] for each successor generated before
/// the `upto`th that is not handed on yet: those the CONSTRAINT pruned
///
/// # Safety
/// As [`hand_on`]'s
unsafe fn hand_on_constrained(buf: &mut StateBuf, f: Forward, upto: u64) {
    while buf.forwarded_generated < upto {
        buf.forwarded_generated += 1;
        // SAFETY: `forward` set `f` from the callback it holds borrowed for the call
        unsafe { (f.each)(f.ctx, Forwarded::Constrained) };
    }
}

/// Hands `each` a [`Forwarded::Constrained`] for each successor generated before the `upto`th
/// past the `counted` handed on, counting them
fn constrained_until<F: FnMut(Forwarded<'_>)>(each: &mut F, counted: &mut u64, upto: u64) {
    while *counted < upto {
        *counted += 1;
        each(Forwarded::Constrained);
    }
}

unsafe extern "C" fn grow_state_buf(sink: *mut Sink) {
    // SAFETY: the sink is the first field of a repr(C) StateBuf, and compiled code calls grow
    // only on the sink StateBuf::sink handed out
    let buf = unsafe { &mut *(sink as *mut StateBuf) };
    let words = buf.words;
    if let Some(f) = buf.forward {
        // SAFETY: the compiled code wrote `len` whole states from `states`
        unsafe { hand_on(buf, f) };
    }
    unsafe {
        buf.store.set_len(buf.sink.len as usize * words);
        buf.gens.set_len(if buf.placing() {
            buf.sink.len as usize
        } else {
            0
        });
    }
    let want = buf.store.len().max(words * 64);
    buf.store.reserve(want);
    if buf.placing() {
        buf.gens.reserve(want / words);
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
    /// For a model without the checker's runtime that has `invariant_failed`: a model with it
    /// runs each invariant's effects only as `invariants_hold` checks them in order
    pub invariant_failed: Option<InvariantFailedFn>,
    /// For a model that calls the checker's runtime
    pub rt_start: Option<RtStartFn>,
}

/// A model compiled to native code
pub struct CompiledModel {
    code: Code,
    entry: EntryPoints,
    meta: Meta,
    compile_time: Duration,
}

fn lower(src: &str) -> Result<Module, Error> {
    warpspec_lir::lower(src).map_err(|e| Error::new("module", e.to_string()))
}

fn lower_checking_pruned(src: &str) -> Result<Module, Error> {
    warpspec_lir::rust::lower_checking_pruned(src).map_err(|e| Error::new("module", e.to_string()))
}

impl CompiledModel {
    /// Lowers the generated model `src` (model/gen/*.rs) with the checks TLC makes on the
    /// states CONSTRAINT or ACTION_CONSTRAINT prunes, and compiles it
    pub fn from_source(src: &str) -> Result<Self, Error> {
        Self::compile(&lower_checking_pruned(src)?)
    }

    /// [`Self::from_source`] for a model that may check pruned states, leaving those checks out,
    /// as [`Self::compile_skipping_pruned_checks`] does
    pub fn from_source_skipping_pruned_checks(src: &str) -> Result<Self, Error> {
        Self::compile_skipping_pruned_checks(&lower(src)?)
    }

    /// Compiles `m`'s entry points. A model that checks the states CONSTRAINT or
    /// ACTION_CONSTRAINT prunes (`Meta::pruned_checks`) is refused unless it was lowered with
    /// those checks (`Meta::pruned_lowered`): without them a search on the code would pass a
    /// violation only a pruned state shows
    pub fn compile(m: &Module) -> Result<Self, Error> {
        Self::compile_with(m, None)
    }

    /// [`Self::compile`] against the checker's runtime, which a model that calls it needs, and
    /// a new arena for a model that calls one
    pub fn compile_with(m: &Module, runtime: Option<Runtime>) -> Result<Self, Error> {
        Self::compile_in(m, &Hosts::new(m, runtime))
    }

    /// [`Self::compile`] against `hosts`
    pub fn compile_in(m: &Module, hosts: &Hosts) -> Result<Self, Error> {
        if m.meta.pruned_checks && !m.meta.pruned_lowered {
            return Err(Error::new(
                "module",
                "the module was lowered without the checks TLC makes on the states CONSTRAINT or \
                 ACTION_CONSTRAINT prunes; lower it with warpspec_lir::rust::lower_checking_pruned",
            ));
        }
        Self::compile_skipping_pruned_checks_with(m, hosts)
    }

    /// [`Self::compile`] for a model that may check pruned states, leaving those checks out: for
    /// a caller that counts kept states or compares entry points and reports no verdict
    pub fn compile_skipping_pruned_checks(m: &Module) -> Result<Self, Error> {
        Self::compile_skipping_pruned_checks_with(m, &Hosts::new(m, None))
    }

    /// [`Self::compile_skipping_pruned_checks`] against the checker's runtime
    fn compile_skipping_pruned_checks_with(m: &Module, hosts: &Hosts) -> Result<Self, Error> {
        let start = Instant::now();
        let image = ModelImage::compile_skipping_pruned_checks(m, hosts.runtime.is_some())?;
        let mut model = image.load_in(hosts)?;
        model.compile_time = start.elapsed();
        Ok(model)
    }

    /// u64 words per state
    pub fn words(&self) -> usize {
        self.meta.words as usize
    }

    /// What the host needs besides the code: Init's states, the invariants' names, ...
    pub fn meta(&self) -> &Meta {
        &self.meta
    }

    /// The arena the code calls, for a model that has one: its handles name the values in
    /// the states the code produces
    pub fn arena(&self) -> Option<&Arc<Arena>> {
        self.code.arena()
    }

    /// The time `compile` took, Cranelift's code generation included, or
    /// [`ModelImage::load`] the image
    pub fn compile_time(&self) -> Duration {
        self.compile_time
    }

    /// The raw entry points, valid while `self` lives
    pub fn entry_points(&self) -> EntryPoints {
        let _ = &self.code;
        self.entry
    }

    /// Appends `s`'s successors that satisfy the CONSTRAINT to `out`, counting what Next
    /// generated there too; returns the successors generated (0 is a deadlock)
    pub fn successors(&self, s: &[u64], out: &mut StateBuf) -> u32 {
        assert_eq!(s.len(), self.words(), "a state of the model's width");
        assert_eq!(out.words, self.words(), "a buffer of the model's width");
        // only code compiled with a runtime records each state's place
        out.set_placing(self.entry.rt_start.is_some());
        let sink = out.sink();
        // SAFETY: `s` holds one state and is not `out`'s buffer, and the code keeps the Sink
        // contract
        unsafe {
            let n = (self.entry.successors)(s.as_ptr(), sink);
            out.finish();
            n
        }
    }

    /// 0 when every invariant holds in `s`, else the code of the first that fails
    pub fn invariants_hold(&self, s: &[u64]) -> u32 {
        assert_eq!(s.len(), self.words(), "a state of the model's width");
        // SAFETY: `s` holds one state
        unsafe { (self.entry.invariants_hold)(std::ptr::null_mut(), s.as_ptr()) }
    }

    pub fn fingerprint(&self, s: &[u64]) -> u64 {
        assert_eq!(s.len(), self.words(), "a state of the model's width");
        // SAFETY: `s` holds one state
        unsafe { (self.entry.fingerprint)(std::ptr::null_mut(), s.as_ptr()) }
    }

    /// The code of the invariant at the 1-based index `k` alone, 0 when it holds; `None` for a
    /// model that checks its invariants only in order (see [`EntryPoints::invariant_failed`])
    pub fn invariant_failed(&self, s: &[u64], k: u32) -> Option<u32> {
        assert_eq!(s.len(), self.words(), "a state of the model's width");
        let f = self.entry.invariant_failed?;
        // SAFETY: `s` holds one state
        Some(unsafe { f(std::ptr::null_mut(), s.as_ptr(), k) })
    }
}

/// A model's `successors` compiled to record each emitted state's place among the successors
/// Next generated ([`Sink`]'s `gen_at`), for a search that places the pruned ones among the
/// kept ones, such as one that stops where TLC does. [`CompiledModel`]'s own `successors`
/// leaves that store out for a model without a [`Runtime`], so the plain search does not pay
/// for it; a model with one records the places there already
pub struct PlacedSuccessors {
    _code: Code,
    successors: SuccessorsFn,
}

// SAFETY: as CompiledModel's: the code is immutable once finalized
unsafe impl Send for PlacedSuccessors {}
unsafe impl Sync for PlacedSuccessors {}

impl PlacedSuccessors {
    /// Compiles `m`'s `successors` against `hosts`, the runtime and arena the model's
    /// [`CompiledModel`] was loaded with; `m` is the module that model was compiled from, so
    /// both emit the same successors
    pub fn compile_with(m: &Module, hosts: &Hosts) -> Result<Self, Error> {
        if m.meta.pruned_checks && !m.meta.pruned_lowered {
            return Err(Error::new(
                "module",
                "the module was lowered without the checks TLC makes on the states CONSTRAINT or \
                 ACTION_CONSTRAINT prunes; lower it with warpspec_lir::rust::lower_checking_pruned",
            ));
        }
        check_entry_points(m)?;
        let optimized = warpspec_lir::opt::optimize(m);
        let jit = Image::compile(
            &optimized,
            &[Export::placed("successors")],
            hosts.runtime.is_some(),
        )?
        .load(hosts)?;
        // SAFETY: check_entry_points fixed the signature the image compiled it with
        let successors =
            unsafe { std::mem::transmute::<*const u8, SuccessorsFn>(jit.ptr("successors")?) };
        Ok(PlacedSuccessors {
            _code: jit.code,
            successors,
        })
    }

    /// The entry point, valid while `self` lives: [`EntryPoints::successors`]'s, recording the
    /// places; run it on a [`StateBuf`] told so ([`StateBuf::set_placing`])
    pub fn entry(&self) -> SuccessorsFn {
        self.successors
    }
}

/// A model compiled to relocatable native code and not yet loaded: what
/// [`CompiledModel`] loads, and what [`wscode`] keeps on disk for another process to load
#[derive(Clone, Debug, PartialEq)]
pub struct ModelImage {
    image: Image,
    meta: Meta,
    /// Whether the image has `invariant_failed`
    one_by_one: bool,
    /// What the model's arena starts from, for a model whose code calls one
    intern: Option<Intern>,
}

impl ModelImage {
    /// [`CompiledModel::compile`]'s compilation, against the checker's runtime when `runtime`
    /// is set, which a model that calls it needs and must then be loaded with
    pub fn compile(m: &Module, runtime: bool) -> Result<Self, Error> {
        if m.meta.pruned_checks && !m.meta.pruned_lowered {
            return Err(Error::new(
                "module",
                "the module was lowered without the checks TLC makes on the states CONSTRAINT or \
                 ACTION_CONSTRAINT prunes; lower it with warpspec_lir::rust::lower_checking_pruned",
            ));
        }
        Self::compile_skipping_pruned_checks(m, runtime)
    }

    /// [`CompiledModel::compile_skipping_pruned_checks`]'s compilation
    pub fn compile_skipping_pruned_checks(m: &Module, runtime: bool) -> Result<Self, Error> {
        check_entry_points(m)?;
        let mut exports = vec![
            Export::plain("successors"),
            Export::abi("invariants_hold"),
            Export::abi("fingerprint"),
        ];
        if m.meta.runtime {
            exports.push(Export::plain("rt_start"));
        }
        let one_by_one = !m.meta.runtime && m.func("invariant_failed").is_some();
        if one_by_one {
            exports.push(Export::abi("invariant_failed"));
        }
        // only what the entry points call is compiled, so only that is optimized
        let names: Vec<&str> = exports.iter().map(|e| e.name).collect();
        let optimized = warpspec_lir::opt::optimize_reachable(m, &names);
        let m = &optimized;
        Ok(ModelImage {
            image: Image::compile(m, &exports, runtime)?,
            meta: m.meta.clone(),
            one_by_one,
            intern: m.intern.clone(),
        })
    }

    /// What a load of the image calls: `runtime`, and a new arena seeded as the model seeds
    /// its own, for a model that has one. Every compilation of the model that one search runs
    /// (its traced successors, its liveness atoms) must load against the same
    pub fn hosts(&self, runtime: Option<Runtime>) -> Hosts {
        Hosts {
            runtime,
            arena: self.intern.as_ref().map(Arena::new),
        }
    }

    /// Maps the code executable, calling `runtime`'s functions where the model calls the
    /// checker's runtime, and a new arena for a model that has one
    pub fn load(&self, runtime: Option<Runtime>) -> Result<CompiledModel, Error> {
        self.load_in(&self.hosts(runtime))
    }

    /// Maps the code executable against `hosts`
    pub fn load_in(&self, hosts: &Hosts) -> Result<CompiledModel, Error> {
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
        // SAFETY: check_entry_points fixed these signatures, rt_start's included, which the
        // image compiled them with; an image read back from disk is one whose reader vouched
        // it is this build's (`wscode::Artifact::decode`)
        let entry = unsafe {
            EntryPoints {
                successors: std::mem::transmute::<*const u8, SuccessorsFn>(succ),
                invariants_hold: std::mem::transmute::<*const u8, InvariantsFn>(inv),
                fingerprint: std::mem::transmute::<*const u8, FingerprintFn>(fp),
                invariant_failed: failed
                    .map(|f| std::mem::transmute::<*const u8, InvariantFailedFn>(f)),
                rt_start: rt_start.map(|f| std::mem::transmute::<*const u8, RtStartFn>(f)),
            }
        };
        Ok(CompiledModel {
            code: jit.code,
            entry,
            meta: self.meta.clone(),
            compile_time: start.elapsed(),
        })
    }

    /// What the host needs besides the code, as [`CompiledModel::meta`]
    pub fn meta(&self) -> &Meta {
        &self.meta
    }

    /// The bytes the code, its constants and its import table map
    pub fn code_size(&self) -> usize {
        self.image.size()
    }

    pub(crate) fn parts(&self) -> (&Image, &Meta, bool, Option<&Intern>) {
        (
            &self.image,
            &self.meta,
            self.one_by_one,
            self.intern.as_ref(),
        )
    }

    pub(crate) fn from_parts(
        image: Image,
        meta: Meta,
        one_by_one: bool,
        intern: Option<Intern>,
    ) -> Self {
        ModelImage {
            image,
            meta,
            one_by_one,
            intern,
        }
    }
}

impl bfs::Model for CompiledModel {
    fn words(&self) -> usize {
        self.words()
    }

    fn init(&self) -> &[u64] {
        &self.meta.init
    }

    fn init_generated(&self) -> u64 {
        self.meta.init_generated
    }

    fn check_deadlock(&self) -> bool {
        self.meta.check_deadlock
    }

    fn init_pruned(&self) -> &[u32] {
        &self.meta.init_pruned
    }

    #[inline]
    fn successors(&self, s: &[u64], out: &mut StateBuf) -> u32 {
        CompiledModel::successors(self, s, out)
    }

    #[inline]
    fn invariants_hold(&self, s: &[u64]) -> u32 {
        CompiledModel::invariants_hold(self, s)
    }

    #[inline]
    fn fingerprint(&self, s: &[u64]) -> u64 {
        CompiledModel::fingerprint(self, s)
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

/// The host target Cranelift compiles models for, such as `aarch64-apple-darwin`, or why it
/// cannot compile for this host
pub fn host_target() -> Result<String, Error> {
    image::host_isa().map(|isa| isa.triple().to_string())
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
pub fn compile_functions(m: &Module, exports: &[&str]) -> Result<CompiledFunctions, Error> {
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
