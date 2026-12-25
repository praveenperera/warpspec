//! Why a lowering stops: a capability the compiled path lacks, which another engine can check,
//! kept apart from a defect in the lowering or a module the LIR builder refuses, which no
//! fallback may hide
//!
//! The LIR builder's closures return only a [`BuildError`], so a walk inside one hands any
//! other [`Stop`] to the [`Carry`] of that one builder call, which gives it back once the
//! builder has unwound

use std::cell::Cell;
use std::fmt;

use warpspec_lir::build::{BuildError, BuildResult};
use warpspec_value::ResourceStop;

use crate::pipeline::control::{ControlledError, Halt};
use crate::pipeline::types::{Budget, DeclineReason, GenerationLimit};

/// Refuse the artifact without turning a generation budget into a TLC fault
pub(super) fn budget(
    what: Budget,
    size: usize,
    limit: GenerationLimit,
) -> Result<(), DeclineReason> {
    let size = u64::try_from(size).unwrap_or(u64::MAX);
    if size > limit.ceiling().get() {
        return Err(DeclineReason::Budget { what, size, limit });
    }
    Ok(())
}

/// Why a lowering walk stopped
#[derive(Debug)]
pub enum Stop {
    /// The model needs what the compiled path cannot do as TLC does
    Decline(DeclineReason),
    /// The lowering broke one of its own invariants
    Bug(String),
    /// The LIR builder refused what the lowering emitted
    Build(BuildError),
    /// The caller stopped the compilation
    Halted(Halt),
}

/// The result of a lowering step
pub type LR<T> = Result<T, Stop>;

impl From<BuildError> for Stop {
    fn from(e: BuildError) -> Self {
        Stop::Build(e)
    }
}

impl From<Halt> for Stop {
    fn from(halt: Halt) -> Self {
        Stop::Halted(halt)
    }
}

impl From<DeclineReason> for Stop {
    fn from(d: DeclineReason) -> Self {
        Stop::Decline(d)
    }
}

/// A defect in the lowering, which stops the check rather than choose another engine
pub fn bug<T>(why: impl Into<String>) -> LR<T> {
    Err(Stop::Bug(why.into()))
}

/// Why [`lower`](super::lower) gave no module
#[derive(Debug)]
pub enum LowerError {
    /// A capability the compiled path lacks or a layout limit: another engine checks the model
    Declined(DeclineReason),
    /// A defect in the compiler: a plan that breaks the layout contract, a broken lowering
    /// invariant, or a module the LIR builder or verifier refuses
    Internal(String),
}

impl fmt::Display for LowerError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Declined(d) => write!(f, "{d}"),
            Self::Internal(why) => write!(f, "internal compiler error: {why}"),
        }
    }
}

impl std::error::Error for LowerError {}

impl From<DeclineReason> for LowerError {
    fn from(d: DeclineReason) -> Self {
        LowerError::Declined(d)
    }
}

impl From<Stop> for ControlledError {
    fn from(s: Stop) -> Self {
        Self::Lower(match s {
            Stop::Decline(d) => LowerError::Declined(d),
            Stop::Bug(why) => LowerError::Internal(why),
            Stop::Halted(halt) => return Self::Halted(halt),
            Stop::Build(BuildError::Budget(e)) => LowerError::Declined(e.into()),
            Stop::Build(BuildError::CapacityOverflow(table)) => {
                LowerError::Declined(DeclineReason::ResourceLimit {
                    expr: None,
                    stop: ResourceStop::Capacity { table },
                })
            }
            Stop::Build(e) => LowerError::Internal(format!("the LIR module does not build: {e}")),
        })
    }
}

/// Holds the [`Stop`] a closure of one builder call ends with while the builder unwinds
#[derive(Default)]
pub struct Carry(Cell<Option<Stop>>);

impl Carry {
    /// The closure's answer to the builder: a build error passes through, any other stop waits
    /// here and the builder unwinds on a stand-in error it never reports
    pub fn hold<T>(&self, r: LR<T>) -> BuildResult<T> {
        r.map_err(|s| match s {
            Stop::Build(e) => e,
            s => {
                // the builder runs no closure after one fails, so the first stop is the one
                let first = self.0.take().unwrap_or(s);
                self.0.set(Some(first));
                BuildError::UnsupportedExpression("a lowering stop the carry holds".into())
            }
        })
    }

    /// The builder's answer, with the stop a closure handed over in place of its stand-in. A
    /// builder that finished after a closure stopped dropped that closure's error, which is a
    /// defect rather than a module to keep
    fn give<T>(self, r: BuildResult<T>) -> LR<T> {
        match (self.0.into_inner(), r) {
            (Some(held), Err(_)) => Err(held),
            (Some(held), Ok(_)) => Err(Stop::Bug(format!(
                "the LIR builder finished after a closure stopped with {held:?}"
            ))),
            (None, r) => r.map_err(Stop::Build),
        }
    }
}

/// Runs one builder call whose closures answer through `k.hold`
pub fn carry<T>(call: impl FnOnce(&Carry) -> BuildResult<T>) -> LR<T> {
    let k = Carry::default();
    let r = call(&k);
    k.give(r)
}

#[cfg(test)]
mod tests {
    use warpspec_lir::build::{BuildError, BuildResult};
    use warpspec_value::ResourceStop;

    use super::{LR, Stop, carry};
    use crate::pipeline::types::DeclineReason;

    fn limit() -> DeclineReason {
        DeclineReason::ResourceLimit {
            expr: None,
            stop: ResourceStop::Deadline,
        }
    }

    /// A builder call that runs its closure and stops on the first error, as the LIR builder
    /// does
    fn build<T>(f: impl FnOnce() -> BuildResult<T>) -> BuildResult<T> {
        f()
    }

    #[test]
    fn a_closure_stop_comes_back_typed_through_the_builder() {
        // a decline keeps its typed cause past the builder's stand-in error
        let r: LR<()> = carry(|k| build(|| k.hold(Err(Stop::Decline(limit())))));
        assert!(matches!(r, Err(Stop::Decline(d)) if d == limit()));
        // the first stop of several is the one kept
        let r: LR<()> = carry(|k| {
            let _ = k.hold::<()>(Err(Stop::Bug("first".into())));
            build(|| k.hold(Err(Stop::Decline(limit()))))
        });
        assert!(matches!(r, Err(Stop::Bug(why)) if why == "first"));
        // the builder's own refusal passes through as itself
        let r: LR<()> = carry(|k| {
            build(|| {
                k.hold(Err(Stop::Build(BuildError::UnsupportedExpression(
                    "x".into(),
                ))))
            })
        });
        assert!(matches!(
            r,
            Err(Stop::Build(BuildError::UnsupportedExpression(why))) if why == "x"
        ));
        // a builder that finishes after a closure stopped is a defect, not a module
        let r: LR<u8> = carry(|k| {
            let _ = k.hold::<()>(Err(Stop::Decline(limit())));
            Ok(1)
        });
        assert!(matches!(r, Err(Stop::Bug(_))));
        assert!(matches!(carry(|_| Ok::<_, BuildError>(7)), Ok(7)));
    }
}
