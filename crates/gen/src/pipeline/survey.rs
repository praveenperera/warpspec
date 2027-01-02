//! Every reason a GPU target refuses one check, for a report on the check. [`compile`] stops
//! at the first, so a caller that only needs the verdict's answer pays for no more than that
//!
//! [`compile`]: super::compile

pub use warpspec_sema::hir::OpId;
pub use warpspec_sema::overrides::{JavaOverride, OverrideEffect};
use warpspec_sema::startup::CompilerInput;

use super::control::{ControlledError, PollState, Polling, Unbounded};
use super::types::{CompileOptions, CompiledPackage, DeclineReason, LowerError};
use super::{analysis, schema};

/// One reason a GPU target refuses a check
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum GpuRefusal {
    /// The search calls a TLC runtime operator, whose effect no GPU kernel performs
    Runtime(RuntimeUse),
    /// What the compiler declined
    Declined(DeclineReason),
}

/// A TLC runtime operator whose effect the search may perform
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RuntimeUse {
    /// The operator, such as `PrintT`
    pub operator: JavaOverride,
    /// The definitions that apply it
    pub within: Vec<OpId>,
}

impl RuntimeUse {
    /// Every use in the search of `input`, which a check names once its compilation has declined
    /// the effect. Empty where the input declines for another reason first
    pub fn all(input: &CompilerInput<'_>, options: CompileOptions) -> Vec<Self> {
        analysis::runtime_uses(input, options)
    }
}

impl From<DeclineReason> for GpuRefusal {
    fn from(reason: DeclineReason) -> Self {
        Self::Declined(reason)
    }
}

/// What the compiler makes of one check for the GPU
#[derive(Debug)]
pub enum Survey {
    /// The package a GPU check of the input would run
    Admitted(Box<CompiledPackage>),
    /// The refusals, of which `compile` returns the first pass's first
    Refused {
        /// The first
        first: GpuRefusal,
        /// The others
        rest: Vec<GpuRefusal>,
    },
}

impl Survey {
    /// The survey of `input`, whose request is a GPU target. An error is a compiler defect,
    /// never a refusal
    pub fn of(input: &CompilerInput<'_>, options: CompileOptions) -> Result<Self, String> {
        let mut refusals: Vec<GpuRefusal> = Vec::new();
        for reason in analysis::uncompiled(input) {
            // the conjuncts of one PROPERTY share its name
            if !refusals.contains(&GpuRefusal::Declined(reason.clone())) {
                refusals.push(reason.into());
            }
        }
        let state = PollState::default();
        let control = Polling::new(&Unbounded, &state);
        match analysis::survey(input, options, control) {
            Ok((facts, effects)) => {
                let unpacked = schema::unpacked(facts);
                refusals.extend(unpacked.into_iter().map(GpuRefusal::Declined));
                refusals.extend(effects);
            }
            Err(e) => match ControlledError::unbounded(e) {
                LowerError::Declined(reason) => refusals.push(reason.into()),
                LowerError::Internal(why) => return Err(why),
            },
        }
        let mut refusals = refusals.into_iter();
        if let Some(first) = refusals.next() {
            return Ok(Self::Refused {
                first,
                rest: refusals.collect(),
            });
        }
        match super::compile(input, options) {
            Ok(package) => Ok(Self::Admitted(Box::new(package))),
            Err(LowerError::Declined(reason)) => Ok(Self::one(reason.into())),
            Err(LowerError::Internal(why)) => Err(why),
        }
    }

    fn one(first: GpuRefusal) -> Self {
        Self::Refused {
            first,
            rest: Vec::new(),
        }
    }
}
