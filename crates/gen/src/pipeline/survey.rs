//! Every reason a GPU target refuses one check, for a report on the check. [`compile`] stops
//! at the first, so a caller that only needs the verdict's answer pays for no more than that
//!
//! [`compile`]: super::compile

pub use warpspec_sema::hir::OpId;
pub use warpspec_sema::overrides::{JavaOverride, OverrideEffect};
use warpspec_sema::startup::CompilerInput;

use super::lower::LowerError;
use super::types::{CompileOptions, CompiledPackage, DeclineReason};
use super::{analysis, schema};

/// One reason a GPU target refuses a check
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum GpuRefusal {
    /// The search calls a TLC runtime operator, whose effect no GPU kernel performs
    Runtime {
        /// The operator, such as `PrintT`
        operator: JavaOverride,
        /// The definitions that apply it
        within: Vec<OpId>,
    },
    /// What the compiler declined
    Declined(DeclineReason),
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
        let solved = match analysis::survey(input, options) {
            Ok((solved, effects)) => {
                refusals.extend(
                    schema::unpacked(&solved)
                        .into_iter()
                        .map(GpuRefusal::Declined),
                );
                refusals.extend(effects);
                Some(solved)
            }
            Err(refusal) => {
                refusals.push(refusal);
                None
            }
        };
        let mut refusals = refusals.into_iter();
        let solved = match (refusals.next(), solved) {
            (None, Some(solved)) => solved,
            (Some(first), _) => {
                return Ok(Self::Refused {
                    first,
                    rest: refusals.collect(),
                });
            }
            (None, None) => return Err("a check with no solve gave no refusal".into()),
        };
        match super::package(solved) {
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
