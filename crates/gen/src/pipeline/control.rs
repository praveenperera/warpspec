//! Stopping a compilation another thread no longer needs
//!
//! A long pass asks its [`CompileControl`] now and then whether to go on. A stop is a
//! [`Halt`], never a [`DeclineReason`]: it says nothing about the model. Only
//! [`compile_under`](super::compile_under) can return one, as a [`ControlledError`]

use std::cell::Cell;
use std::fmt;
use std::ops::ControlFlow;

use super::lower::LowerError;
use super::types::DeclineReason;

/// Why a compilation stopped before it finished
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Halt {
    /// Another engine answered the check first
    Answered,
    /// The time the caller allowed ran out
    Deadline,
}

/// What a compilation asks as it works
pub trait CompileControl {
    /// Whether to go on, asked often enough that a stop takes effect quickly
    fn poll(&self) -> ControlFlow<Halt>;
}

/// A compilation nothing stops
#[derive(Clone, Copy, Debug, Default)]
pub struct Unbounded;

impl CompileControl for Unbounded {
    fn poll(&self) -> ControlFlow<Halt> {
        ControlFlow::Continue(())
    }
}

/// Why a compilation under a [`CompileControl`] gave no package
#[derive(Debug)]
pub enum ControlledError {
    /// The compiler gave none
    Lower(LowerError),
    /// The control stopped the compilation, which says nothing about the model
    Halted(Halt),
}

impl ControlledError {
    /// The error of a compilation under [`Unbounded`], which never stops one
    pub(crate) fn unbounded(self) -> LowerError {
        match self {
            Self::Lower(e) => e,
            Self::Halted(halt) => {
                LowerError::Internal(format!("a compilation nothing stops was stopped: {halt:?}"))
            }
        }
    }
}

impl fmt::Display for ControlledError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Lower(e) => e.fmt(f),
            Self::Halted(Halt::Answered) => f.write_str("another engine answered first"),
            Self::Halted(Halt::Deadline) => f.write_str("the compilation ran out of time"),
        }
    }
}

impl std::error::Error for ControlledError {}

impl From<LowerError> for ControlledError {
    fn from(e: LowerError) -> Self {
        Self::Lower(e)
    }
}

impl From<DeclineReason> for ControlledError {
    fn from(reason: DeclineReason) -> Self {
        Self::Lower(reason.into())
    }
}

impl From<Halt> for ControlledError {
    fn from(halt: Halt) -> Self {
        Self::Halted(halt)
    }
}

/// Units of work between two polls
const STRIDE: u32 = 1024;

/// The control of one compilation, polled once per [`STRIDE`] units of work and once between
/// passes. The first stop it sees holds for the rest of the compilation
#[derive(Clone, Copy)]
pub(crate) struct Polling<'c> {
    control: &'c dyn CompileControl,
    state: &'c PollState,
}

/// What a compilation's polls have seen so far
#[derive(Debug, Default)]
pub(crate) struct PollState {
    work: Cell<u32>,
    stopped: Cell<Option<Halt>>,
}

impl<'c> Polling<'c> {
    pub fn new(control: &'c dyn CompileControl, state: &'c PollState) -> Self {
        Polling { control, state }
    }

    /// Asks the control now
    pub fn check(self) -> Result<(), Halt> {
        if let Some(halt) = self.state.stopped.get() {
            return Err(halt);
        }
        match self.control.poll() {
            ControlFlow::Continue(()) => Ok(()),
            ControlFlow::Break(halt) => {
                self.state.stopped.set(Some(halt));
                Err(halt)
            }
        }
    }

    /// Counts one unit of work, asking the control once per [`STRIDE`]
    pub fn tick(self) -> Result<(), Halt> {
        let work = self.state.work.get() + 1;
        if work < STRIDE {
            self.state.work.set(work);
            return match self.state.stopped.get() {
                Some(halt) => Err(halt),
                None => Ok(()),
            };
        }
        self.state.work.set(0);
        self.check()
    }
}
