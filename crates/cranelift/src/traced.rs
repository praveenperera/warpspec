//! The model's trace walks ([`warpspec_lir::traced`]) compiled to native code, for
//! counterexample traces: each successor with the slot that built it, and the first build that
//! stops the search
//!
//! The search never calls them, so they are compiled apart from [`crate::CompiledModel`],
//! only when a trace is wanted. The walk itself is the LIR function every backend runs; this
//! module supplies only its sink ([`TraceSink`]), whose functions hand each event to a Rust
//! closure

use std::any::Any;
use std::ops::ControlFlow;
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};

use warpspec_abi::FaultKind;
use warpspec_lir::traced::{Event, Outcome, TRACE_FAULT_FN, TraceWalk};
use warpspec_lir::{VerifiedModule, opt};

use crate::Error;
use crate::image::{Code, Export, Image, Reader};

type WalkFn = unsafe extern "C" fn(*const u64, *mut TraceSink) -> u32;
type FaultFn = unsafe extern "C" fn(*const u64, u32, *const u64) -> u32;
type BuildFn<'a> =
    unsafe extern "C" fn(*mut TraceSink<'a>, u32, u32, u32, u32, u64, *const u64, *const u64) -> u8;

/// The first build of a state that stops the search, as [`TracedModel::first_failure`] finds
/// it
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FirstFailure {
    /// The build left the state encoding or raised an error: the `FAULT_*` code the model's
    /// `fault` gives (encoding limit for a model without it), the overflow site its failed check left,
    /// and the cursor its slot started from (empty for a slot without one), from which the
    /// model's `pruned_var` decodes the successor a `FAULT_PRUNING` check stopped on
    Overflow {
        slot: u32,
        fault: FaultKind,
        site: u64,
        it: Vec<u64>,
    },
    /// The build's successor was pruned, and its checks failed with the code asked for
    Pruned { slot: u32 },
}

impl FirstFailure {
    pub fn slot(&self) -> u32 {
        match *self {
            Self::Overflow { slot, .. } | Self::Pruned { slot } => slot,
        }
    }
}

/// The trace sink compiled walks call: one function per [`TraceEvent`], each returning 1 to
/// stop the walk, at the byte offsets [`trace_layout`] gives
#[repr(C)]
pub(crate) struct TraceSink<'a> {
    kept: unsafe extern "C" fn(*mut TraceSink<'a>, u32, u32, *const u64) -> u8,
    overflow: unsafe extern "C" fn(*mut TraceSink<'a>, u32, u64, u8, *const u64) -> u8,
    pruned: unsafe extern "C" fn(*mut TraceSink<'a>, u32, u32, *const u64) -> u8,
    build: BuildFn<'a>,
    words: usize,
    famw: usize,
    on: &'a mut dyn FnMut(Event<'_>) -> ControlFlow<()>,
    /// A panic of `on`, held across the compiled code and raised again once the walk returns
    panic: Option<Box<dyn Any + Send>>,
}

/// Byte offsets of [`TraceSink`]'s functions, as the compiled code addresses them
pub(crate) mod trace_layout {
    use warpspec_lir::ir::TraceEvent;

    pub const KEPT: i32 = 0;
    pub const OVERFLOW: i32 = 8;
    pub const PRUNED: i32 = 16;
    pub const BUILD: i32 = 24;

    /// The offset of the function that takes `ev`
    pub fn offset(ev: &TraceEvent) -> i32 {
        match ev {
            TraceEvent::Kept { .. } => KEPT,
            TraceEvent::Overflow { .. } => OVERFLOW,
            TraceEvent::Pruned { .. } => PRUNED,
            TraceEvent::Build { .. } => BUILD,
        }
    }
}

const _: () = {
    assert!(std::mem::offset_of!(TraceSink<'static>, kept) == trace_layout::KEPT as usize);
    assert!(std::mem::offset_of!(TraceSink<'static>, overflow) == trace_layout::OVERFLOW as usize);
    assert!(std::mem::offset_of!(TraceSink<'static>, pruned) == trace_layout::PRUNED as usize);
    assert!(std::mem::offset_of!(TraceSink<'static>, build) == trace_layout::BUILD as usize);
};

impl TraceSink<'_> {
    /// Hands `ev` to the closure, holding a panic for after the walk; 1 stops the walk
    fn take(&mut self, ev: Event<'_>) -> u8 {
        if self.panic.is_some() {
            return 1;
        }
        match catch_unwind(AssertUnwindSafe(|| (self.on)(ev))) {
            Ok(ControlFlow::Continue(())) => 0,
            Ok(ControlFlow::Break(())) => 1,
            Err(p) => {
                self.panic = Some(p);
                1
            }
        }
    }
}

/// # Safety
///
/// `sink` is the [`TraceSink`] the walk was called with and `state` holds its `words` words
unsafe extern "C" fn on_kept(
    sink: *mut TraceSink<'_>,
    slot: u32,
    copies: u32,
    state: *const u64,
) -> u8 {
    // SAFETY: as the function's contract says
    let sink = unsafe { &mut *sink };
    // SAFETY: the walk passes a state of the model's width
    let state = unsafe { std::slice::from_raw_parts(state, sink.words) };
    sink.take(Event::Kept {
        slot,
        copies,
        state,
    })
}

/// # Safety
///
/// `sink` is the [`TraceSink`] the walk was called with and `cursor` holds its `famw` words
unsafe extern "C" fn on_overflow(
    sink: *mut TraceSink<'_>,
    slot: u32,
    site: u64,
    check: u8,
    cursor: *const u64,
) -> u8 {
    // SAFETY: as the function's contract says
    let sink = unsafe { &mut *sink };
    // SAFETY: the walk passes a cursor of the model's cursor width
    let cursor = unsafe { std::slice::from_raw_parts(cursor, sink.famw) };
    sink.take(Event::Overflow {
        slot,
        site,
        check: check != 0,
        cursor,
    })
}

/// # Safety
///
/// As [`on_overflow`]
unsafe extern "C" fn on_pruned(
    sink: *mut TraceSink<'_>,
    slot: u32,
    code: u32,
    cursor: *const u64,
) -> u8 {
    // SAFETY: as the function's contract says
    let sink = unsafe { &mut *sink };
    // SAFETY: as in `on_overflow`
    let cursor = unsafe { std::slice::from_raw_parts(cursor, sink.famw) };
    sink.take(Event::Pruned { slot, code, cursor })
}

/// # Safety
///
/// `sink` is the [`TraceSink`] the walk was called with, `cursor` holds its `famw` words and
/// `state` its `words` words
#[allow(clippy::too_many_arguments)]
unsafe extern "C" fn on_build(
    sink: *mut TraceSink<'_>,
    slot: u32,
    copies: u32,
    outcome: u32,
    code: u32,
    site: u64,
    cursor: *const u64,
    state: *const u64,
) -> u8 {
    // SAFETY: as the function's contract says
    let sink = unsafe { &mut *sink };
    // SAFETY: the walk passes a cursor and a state of the model's widths
    let (cursor, state) = unsafe {
        (
            std::slice::from_raw_parts(cursor, sink.famw),
            std::slice::from_raw_parts(state, sink.words),
        )
    };
    // the walk writes only outcomes `Outcome::of_event` reads; any other stops the walk
    let Some(outcome) = Outcome::of_event(outcome, code, site) else {
        sink.panic = Some(Box::new(format!(
            "trace_build: an outcome no walk reports ({outcome}, {code:#x}, {site:#x})"
        )));
        return 1;
    };
    sink.take(Event::Build {
        slot,
        copies,
        outcome,
        cursor,
        state,
    })
}

/// Widths and flags a compiled trace walk needs at runtime
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct TracedShape {
    words: u64,
    famw: u64,
    family: bool,
    pruned: bool,
}

/// A model's trace walks compiled to relocatable native code, ready to persist in `.wscode`
/// or load against a search's [`crate::Hosts`]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TracedImage {
    image: Image,
    shape: TracedShape,
    runtime: bool,
    module_digest: String,
}

impl TracedImage {
    /// Compiles `m`'s trace walks to a relocatable image, against the checker's runtime when
    /// `runtime` is set
    pub fn compile(m: &VerifiedModule, runtime: bool) -> Result<Self, Error> {
        Self::compile_with(m, runtime, Image::compile)
    }

    pub(crate) fn compile_with(
        m: &VerifiedModule,
        runtime: bool,
        compile: impl FnOnce(&warpspec_lir::ir::Module, &[Export<'_>], bool) -> Result<Image, Error>,
    ) -> Result<Self, Error> {
        let shape = m.shape().ok_or_else(|| {
            Error::new(
                "module",
                "the model has no slot functions for a trace walk to call",
            )
        })?;
        let module_digest = warpspec_lir::wire::module_digest(m.module())
            .map_err(|reason| Error::new("module", reason))?;
        let shape = TracedShape {
            words: shape.words,
            famw: shape.famw,
            family: shape.family,
            pruned: shape.pruned,
        };
        let with = opt::optimize(m);
        let exports = [
            Export::plain(TraceWalk::Full.name()),
            Export::plain(TraceWalk::Builds.name()),
            Export::plain(TraceWalk::Ordered.name()),
            Export::plain(TRACE_FAULT_FN),
        ];
        let image = compile(&with, &exports, runtime)?;
        Ok(TracedImage {
            image,
            shape,
            runtime,
            module_digest,
        })
    }

    /// Maps the compiled trace walks executable against `hosts`
    pub fn load_in(&self, hosts: &crate::Hosts) -> Result<TracedModel, Error> {
        let jit = self.image.load(hosts)?;
        // SAFETY: the signatures below are the ones the image compiled these functions with: a
        // reference is a pointer, a u32 an i32, the sink a pointer; the verifier fixed the
        // walks' and `trace_fault`'s signatures
        let (full, builds, ordered, fault) = unsafe {
            let walk = |name: &str| {
                jit.ptr(name)
                    .map(|p| std::mem::transmute::<*const u8, WalkFn>(p))
            };
            let fault = std::mem::transmute::<*const u8, FaultFn>(jit.ptr(TRACE_FAULT_FN)?);
            (
                walk(TraceWalk::Full.name())?,
                walk(TraceWalk::Builds.name())?,
                walk(TraceWalk::Ordered.name())?,
                fault,
            )
        };
        Ok(TracedModel {
            _code: jit.code,
            shape: self.shape,
            full,
            builds,
            ordered,
            fault,
        })
    }

    /// State width in `u64` words that these trace walks were compiled for
    pub(crate) fn words(&self) -> u64 {
        self.shape.words
    }

    /// Whether these trace walks were compiled against the checker's runtime
    pub(crate) fn runtime(&self) -> bool {
        self.runtime
    }

    /// Deterministic SHA-256 digest of the unoptimized module these trace walks were compiled from
    pub(crate) fn module_digest(&self) -> &str {
        &self.module_digest
    }

    pub(crate) fn encode(&self, out: &mut Vec<u8>) -> Result<(), String> {
        out.extend_from_slice(&self.shape.words.to_le_bytes());
        out.extend_from_slice(&self.shape.famw.to_le_bytes());
        out.push(u8::from(self.shape.family));
        out.push(u8::from(self.shape.pruned));
        self.image.encode(out)
    }

    pub(crate) fn decode(
        r: &mut Reader<'_>,
        runtime: bool,
        module_digest: String,
    ) -> Result<Self, String> {
        let words = r.u64()?;
        let famw = r.u64()?;
        let family = match r.take(1)?[0] {
            0 => false,
            1 => true,
            b => return Err(format!("a traced family flag of {b}")),
        };
        let pruned = match r.take(1)?[0] {
            0 => false,
            1 => true,
            b => return Err(format!("a traced pruned flag of {b}")),
        };
        if words == 0 {
            return Err("a traced image of zero-word states".into());
        }
        let image = Image::decode(r)?;
        Ok(TracedImage {
            image,
            shape: TracedShape {
                words,
                famw,
                family,
                pruned,
            },
            runtime,
            module_digest,
        })
    }
}

/// A model's trace walks, compiled to native code
pub struct TracedModel {
    _code: Code,
    shape: TracedShape,
    full: WalkFn,
    builds: WalkFn,
    ordered: WalkFn,
    fault: FaultFn,
}

// SAFETY: as CompiledModel's: the code is immutable once finalized
unsafe impl Send for TracedModel {}
unsafe impl Sync for TracedModel {}

impl TracedModel {
    /// Compiles `m`'s trace walks; fails on a model without the slot functions, which no
    /// generator writes, and on one with an interned-value arena, whose states' handles only
    /// the search's arena reads ([`Self::compile_with`])
    pub fn compile(m: &VerifiedModule) -> Result<Self, Error> {
        if m.intern.is_some() {
            return Err(Error::new(
                "module",
                "the model's states hold handles into its search's arena, which compile_with takes",
            ));
        }
        Self::compile_with(m, &crate::Hosts::new(m, None))
    }

    /// Compiles `m`'s trace walks against `hosts`: the checker's runtime, which a model that
    /// calls it needs, and the arena its search was compiled against
    pub fn compile_with(m: &VerifiedModule, hosts: &crate::Hosts) -> Result<Self, Error> {
        TracedImage::compile(m, hosts.runtime.is_some())?.load_in(hosts)
    }

    /// Runs the walk `which` from `s`, handing `on` each event until it breaks; returns what
    /// `successors` returns, as far as the walk went
    pub fn walk(
        &self,
        which: TraceWalk,
        s: &[u64],
        on: &mut dyn FnMut(Event<'_>) -> ControlFlow<()>,
    ) -> u32 {
        assert_eq!(
            s.len() as u64,
            self.shape.words,
            "a state of the model's width"
        );
        let mut sink = TraceSink {
            kept: on_kept,
            overflow: on_overflow,
            pruned: on_pruned,
            build: on_build,
            words: self.shape.words as usize,
            famw: self.shape.famw as usize,
            on,
            panic: None,
        };
        let f = match which {
            TraceWalk::Full => self.full,
            TraceWalk::Builds => self.builds,
            TraceWalk::Ordered => self.ordered,
        };
        // SAFETY: `s` holds one state; the sink outlives the call, and its functions read the
        // widths it carries
        let n = unsafe { f(s.as_ptr(), &mut sink as *mut TraceSink<'_>) };
        if let Some(p) = sink.panic {
            resume_unwind(p);
        }
        n
    }

    /// The cursor a family's event names, none for a model without families
    fn cursor<'c>(&self, cursor: &'c [u64]) -> &'c [u64] {
        if self.shape.family { cursor } else { &[] }
    }

    /// Calls `f` with each successor of `s` that its slot builds and the CONSTRAINT keeps,
    /// and the slot, in the order `successors` emits them: once per copy it counts
    pub fn traced_successors(&self, s: &[u64], f: &mut dyn FnMut(u32, &[u64])) {
        self.walk(TraceWalk::Builds, s, &mut |ev| {
            if let Event::Kept {
                slot,
                copies,
                state,
            } = ev
            {
                for _ in 0..copies {
                    f(slot, state);
                }
            }
            ControlFlow::Continue(())
        });
    }

    /// Calls `f` with the slot, the failure's code and the cursor of each successor of `s` the
    /// CONSTRAINT or ACTION_CONSTRAINT prunes that fails a check TLC still makes on it, in the
    /// order `successors` reports them, as the generated Rust `trace::pruned` does; nothing for
    /// a model compiled without those checks
    pub fn traced_pruned(&self, s: &[u64], f: &mut dyn FnMut(u32, u32, &[u64])) {
        if !self.shape.pruned {
            return;
        }
        self.walk(TraceWalk::Full, s, &mut |ev| {
            if let Event::Pruned { slot, code, cursor } = ev {
                f(slot, code, self.cursor(cursor));
            }
            ControlFlow::Continue(())
        });
    }

    /// The first build of `s`, in the order `successors` makes them, copy by copy of a
    /// family, that leaves the encoding or raises an error, or whose pruned successor fails
    /// its checks with `pruned_code` when one is given: an earlier copy of a slot stops the
    /// search before a later one of the same slot, as it does any later slot's
    pub fn first_failure(&self, s: &[u64], pruned_code: Option<u32>) -> Option<FirstFailure> {
        self.first_failure_skipping(s, pruned_code, 0)
    }

    /// As [`Self::first_failure`], skipping any build whose `fault` code carries a bit in
    /// `skip_fault_mask` (such as `FAULT_PRUNING`, for checks TLC does not run when
    /// rebuilding a trace's last step)
    pub fn first_failure_skipping(
        &self,
        s: &[u64],
        pruned_code: Option<u32>,
        skip_fault_mask: u32,
    ) -> Option<FirstFailure> {
        // only a pruned code asked for runs `pruned`
        let which = match pruned_code {
            Some(_) if self.shape.pruned => TraceWalk::Full,
            _ => TraceWalk::Builds,
        };
        let mut found = None;
        self.walk(which, s, &mut |ev| {
            found = match ev {
                // the ordered walk alone reports builds, and this one walks another
                Event::Kept { .. } | Event::Build { .. } => None,
                Event::Overflow {
                    slot,
                    site,
                    check,
                    cursor,
                } => {
                    let fault = if check {
                        // SAFETY: `s` holds one state and `cursor` holds `famw` words
                        let code = unsafe { (self.fault)(s.as_ptr(), slot, cursor.as_ptr()) };
                        FaultKind::from_code(code)
                    } else {
                        None
                    }
                    .unwrap_or(FaultKind::EncodingLimit);
                    (fault.to_code() & skip_fault_mask == 0).then(|| FirstFailure::Overflow {
                        slot,
                        fault,
                        site,
                        it: self.cursor(cursor).to_vec(),
                    })
                }
                Event::Pruned { slot, code, .. } => {
                    (Some(code) == pruned_code).then_some(FirstFailure::Pruned { slot })
                }
            };
            match found {
                Some(_) => ControlFlow::Break(()),
                None => ControlFlow::Continue(()),
            }
        });
        found
    }
}
