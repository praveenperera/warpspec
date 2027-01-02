//! A model's walk of Init compiled to native code, delivering the initial states in blocks

use std::any::Any;
use std::ops::ControlFlow;
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};

use warpspec_abi::initial::{InitialEnd, InitialJudgment};
use warpspec_lir::verify::{INITIAL_CONSTRAINT, INITIAL_STATES};
use warpspec_lir::{VerifiedModule, opt};

use crate::image::{Code, Export, Image};
use crate::{Error, Hosts};

type WalkFn = unsafe extern "C" fn(*mut InitialSink) -> u64;
type JudgeFn = unsafe extern "C" fn(*const u64) -> u64;

/// Where `initial_states` puts the states it generates
///
/// The compiled code writes each state's words at `states + len * words`, adds one to `len`,
/// and calls `flush` once `len == cap`. `flush` takes the block, resets `len` to zero, and
/// returns 1 to stop the walk
#[repr(C)]
struct InitialSink<'a> {
    states: *mut u64,
    len: u64,
    cap: u64,
    flush: unsafe extern "C" fn(*mut InitialSink<'a>) -> u8,
    words: usize,
    on: &'a mut dyn FnMut(&[u64]) -> ControlFlow<()>,
    /// A panic of `on`, held across the compiled code and raised again once the walk returns
    panic: Option<Box<dyn Any + Send>>,
}

/// Byte offsets of [`InitialSink`]'s fields, as the compiled code addresses them
pub(crate) mod initial_layout {
    pub const STATES: i32 = 0;
    pub const LEN: i32 = 8;
    pub const CAP: i32 = 16;
    pub const FLUSH: i32 = 24;
}

const _: () = {
    assert!(std::mem::offset_of!(InitialSink<'static>, states) == initial_layout::STATES as usize);
    assert!(std::mem::offset_of!(InitialSink<'static>, len) == initial_layout::LEN as usize);
    assert!(std::mem::offset_of!(InitialSink<'static>, cap) == initial_layout::CAP as usize);
    assert!(std::mem::offset_of!(InitialSink<'static>, flush) == initial_layout::FLUSH as usize);
};

impl InitialSink<'_> {
    /// Hands the block over and empties it; breaks when the closure does, or has panicked
    ///
    /// # Safety
    ///
    /// `states` holds `len` whole states
    unsafe fn deliver(&mut self) -> ControlFlow<()> {
        // SAFETY: as the function's contract says
        let block =
            unsafe { std::slice::from_raw_parts(self.states, self.len as usize * self.words) };
        self.len = 0;
        catch_unwind(AssertUnwindSafe(|| (self.on)(block))).unwrap_or_else(|panic| {
            self.panic = Some(panic);
            ControlFlow::Break(())
        })
    }
}

/// # Safety
///
/// `sink` is the [`InitialSink`] the walk was called with, whose block holds `len` states
unsafe extern "C" fn on_full(sink: *mut InitialSink<'_>) -> u8 {
    // SAFETY: as the function's contract says
    let stop = unsafe { (*sink).deliver() };
    u8::from(stop.is_break())
}

/// A model's Init, and its CONSTRAINTs on an initial state, compiled to native code
pub struct InitialModel {
    _code: Code,
    words: usize,
    walk: WalkFn,
    judge: JudgeFn,
}

// SAFETY: as CompiledModel's: the code is immutable once finalized
unsafe impl Send for InitialModel {}
unsafe impl Sync for InitialModel {}

impl InitialModel {
    /// Compiles `m`'s walk of Init against `hosts`, none for a model whose Init was not lowered
    pub fn compile(m: &VerifiedModule, hosts: &Hosts) -> Result<Option<Self>, Error> {
        if m.func(INITIAL_STATES).is_none() {
            return Ok(None);
        }
        let with = opt::optimize(m);
        let exports = [
            Export::plain(INITIAL_STATES),
            Export::plain(INITIAL_CONSTRAINT),
        ];
        let jit = Image::compile(&with, &exports, hosts.runtime.is_some())?.load(hosts)?;
        // SAFETY: the verifier fixed both functions' signatures: the sink and a state are
        // pointers, and each returns one word
        let (walk, judge) = unsafe {
            (
                std::mem::transmute::<*const u8, WalkFn>(jit.ptr(INITIAL_STATES)?),
                std::mem::transmute::<*const u8, JudgeFn>(jit.ptr(INITIAL_CONSTRAINT)?),
            )
        };
        Ok(Some(InitialModel {
            words: m.meta.words as usize,
            walk,
            judge,
            _code: jit.code,
        }))
    }

    /// Runs Init, handing `on` its states in order in blocks of at most `block` of them, each
    /// `words` words, until it breaks
    pub fn walk(
        &self,
        block: usize,
        on: &mut dyn FnMut(&[u64]) -> ControlFlow<()>,
    ) -> Result<InitialEnd, Error> {
        assert!(block > 0, "a block holds at least one state");
        let mut states = vec![0u64; block * self.words];
        let mut sink = InitialSink {
            states: states.as_mut_ptr(),
            len: 0,
            cap: block as u64,
            flush: on_full,
            words: self.words,
            on,
            panic: None,
        };
        // SAFETY: the block and the sink outlive the call, and the compiled code keeps the
        // sink's contract
        let code = unsafe { (self.walk)(&raw mut sink) };
        // SAFETY: the compiled code wrote `len` whole states
        let last = match sink.len {
            0 => ControlFlow::Continue(()),
            _ => unsafe { sink.deliver() },
        };
        if let Some(panic) = sink.panic {
            resume_unwind(panic);
        }
        let end = InitialEnd::from_code(code).ok_or_else(|| {
            Error::new(
                INITIAL_STATES,
                format!("no walk of Init ends with {code:#x}"),
            )
        })?;
        Ok(match last {
            ControlFlow::Continue(()) => end,
            ControlFlow::Break(()) => InitialEnd::Stopped,
        })
    }

    /// What the CONSTRAINTs say of the initial state `s`
    pub fn judge(&self, s: &[u64]) -> Result<InitialJudgment, Error> {
        assert_eq!(s.len(), self.words, "a state of the model's width");
        // SAFETY: `s` holds one state
        let code = unsafe { (self.judge)(s.as_ptr()) };
        InitialJudgment::from_code(code)
            .ok_or_else(|| Error::new(INITIAL_CONSTRAINT, format!("no judgment is {code:#x}")))
    }
}
