//! Which of the checks TLC makes a lowered module holds
//!
//! A module says so once, in one value with no default, and a verdict comes only from
//! [`CheckCoverage::Complete`]. Every engine asks [`CheckCoverage::verdict`] and matches what it
//! gives; none combines flags of its own

use serde::{Deserialize, Serialize};

/// Whether a module kept every check TLC makes
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum CheckCoverage {
    /// Every check is in the code, so a run of it may report a verdict
    Complete(PrunedChecks),
    /// A probe's lowering left a check out, so no verdict comes from it
    Incomplete(MissingChecks),
}

/// The checks TLC still makes on the states and steps CONSTRAINT or ACTION_CONSTRAINT prunes,
/// as the code has them
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum PrunedChecks {
    /// TLC makes none: nothing is pruned, or nothing pruned has a check
    NotNeeded,
    /// The code makes them, reporting each failure to its sink's `pruned`
    Lowered(PrunedCodes),
}

/// The checks a probe's lowering left out
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum MissingChecks {
    /// Only those on the states CONSTRAINT or ACTION_CONSTRAINT prunes
    Pruned,
    /// An INVARIANT or PROPERTY, and none of those on pruned states
    Configured(PrunedChecks),
    /// An INVARIANT or PROPERTY, and those on pruned states
    ConfiguredAndPruned,
}

/// How the codes of failed checks on pruned states read
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PrunedCodes {
    /// Init's states the CONSTRAINT prunes that fail a check, one code each as `Sink::pruned`
    /// takes it
    pub init: Vec<u32>,
    /// The flag set in the code of a failed `[][A]_v` or initial `[]P` property rather than an
    /// invariant
    pub property: u32,
    /// The code of a successor whose sequence its slot cut short
    pub truncated: u32,
}

impl PrunedCodes {
    /// Codes flagged at the ABI's bits, `init` being the failures among Init's states
    pub fn canonical(init: Vec<u32>) -> Self {
        Self {
            init,
            property: warpspec_abi::PRUNED_PROPERTY,
            truncated: warpspec_abi::PRUNED_TRUNCATED,
        }
    }
}

impl PrunedChecks {
    /// The codes, for a module whose code makes the checks
    pub fn codes(&self) -> Option<&PrunedCodes> {
        match self {
            Self::NotNeeded => None,
            Self::Lowered(codes) => Some(codes),
        }
    }
}

impl CheckCoverage {
    /// Complete, for a model with no check on a pruned state
    pub const UNPRUNED: Self = Self::Complete(PrunedChecks::NotNeeded);

    /// The checks on pruned states a verdict comes with, or what is missing for one. The only
    /// reading that lets a run report a verdict
    pub fn verdict(&self) -> Result<&PrunedChecks, &MissingChecks> {
        match self {
            Self::Complete(pruned) => Ok(pruned),
            Self::Incomplete(missing) => Err(missing),
        }
    }

    /// The codes the module's checks on pruned states give, for a module that has those checks,
    /// whatever else it left out
    pub fn pruned_codes(&self) -> Option<&PrunedCodes> {
        match self {
            Self::Complete(pruned) | Self::Incomplete(MissingChecks::Configured(pruned)) => {
                pruned.codes()
            }
            Self::Incomplete(MissingChecks::Pruned | MissingChecks::ConfiguredAndPruned) => None,
        }
    }

    /// Whether TLC makes checks on pruned states, in the code or left out of it
    pub fn needs_pruned_checks(&self) -> bool {
        match self {
            Self::Complete(pruned) | Self::Incomplete(MissingChecks::Configured(pruned)) => {
                match pruned {
                    PrunedChecks::NotNeeded => false,
                    PrunedChecks::Lowered(_) => true,
                }
            }
            Self::Incomplete(MissingChecks::Pruned | MissingChecks::ConfiguredAndPruned) => true,
        }
    }
}
