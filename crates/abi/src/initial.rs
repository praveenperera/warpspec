//! What a model's walk of Init answers, and its CONSTRAINTs on one initial state
//!
//! `initial_states` hands each state Init generates to its sink and returns an [`InitialEnd`];
//! `initial_constraint` returns an [`InitialJudgment`] of one of them. Each is one word, whose
//! zero is the ordinary answer

use crate::fault::{FAULT_VALID_MASK, FaultKind};

/// Set in a word that answers something other than a fault
const MARK: u64 = 1 << 31;

/// Bit shift of the failed CONSTRAINT's index, above every bit a fault code has
const INDEX_SHIFT: u32 = 12;

/// Bit shift of a fault's site, held as one more than the site so zero names none
const SITE_SHIFT: u32 = 32;

const _: () = assert!(FAULT_VALID_MASK < 1 << INDEX_SHIFT);

/// The CONSTRAINTs a judgment can name
pub const MAX_INITIAL_CONSTRAINTS: u32 = 1 << (31 - INDEX_SHIFT);

/// A fault of Init or of a CONSTRAINT on an initial state
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct InitialFault {
    /// A TLC error, or a stop of the compiled code's own such as a value its encoding cannot
    /// hold
    pub kind: FaultKind,
    /// The generator's site, below `u32::MAX`, none for a check that has none
    pub site: Option<u32>,
}

impl InitialFault {
    const fn to_code(self) -> u64 {
        let site = match self.site {
            Some(site) => {
                assert!(site < u32::MAX);
                site as u64 + 1
            }
            None => 0,
        };
        self.kind.to_code() as u64 | site << SITE_SHIFT
    }

    fn from_code(code: u64) -> Option<Self> {
        let kind = FaultKind::from_code(code as u32)?;
        let site = match code >> SITE_SHIFT {
            0 => None,
            site => Some((site - 1) as u32),
        };
        Some(Self { kind, site })
    }
}

/// How a walk of Init ended
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InitialEnd {
    /// Every path ran: the states handed over are all of Init's
    Complete,
    /// The sink stopped the walk
    Stopped,
    /// The walk stopped after the states handed over
    Fault(InitialFault),
}

impl InitialEnd {
    pub const fn to_code(self) -> u64 {
        match self {
            Self::Complete => 0,
            Self::Stopped => MARK,
            Self::Fault(fault) => fault.to_code(),
        }
    }

    /// The end `code` says, none for a word no walk returns
    pub fn from_code(code: u64) -> Option<Self> {
        match code {
            0 => Some(Self::Complete),
            MARK => Some(Self::Stopped),
            _ => InitialFault::from_code(code).map(Self::Fault),
        }
    }
}

/// What the CONSTRAINTs, in order, say of one initial state
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InitialJudgment {
    Keep,
    Prune,
    /// The `index`th CONSTRAINT stopped
    Fault {
        index: u32,
        fault: InitialFault,
    },
}

impl InitialJudgment {
    /// The word of this judgment, whose index is below [`MAX_INITIAL_CONSTRAINTS`]
    pub const fn to_code(self) -> u64 {
        match self {
            Self::Keep => 0,
            Self::Prune => MARK,
            Self::Fault { index, fault } => {
                assert!(index < MAX_INITIAL_CONSTRAINTS);
                fault.to_code() | (index as u64) << INDEX_SHIFT
            }
        }
    }

    /// The judgment `code` says, none for a word no model returns
    pub fn from_code(code: u64) -> Option<Self> {
        match code {
            0 => Some(Self::Keep),
            MARK => Some(Self::Prune),
            _ => {
                let indexes = u64::from(MAX_INITIAL_CONSTRAINTS - 1) << INDEX_SHIFT;
                Some(Self::Fault {
                    index: ((code & indexes) >> INDEX_SHIFT) as u32,
                    fault: InitialFault::from_code(code & !indexes)?,
                })
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fault::{FaultCause, FaultStage, TrapReason};

    fn faults() -> [InitialFault; 4] {
        [
            (FaultCause::EvalError, FaultStage::Next, Some(0)),
            (
                FaultCause::AssertFalse,
                FaultStage::Constraint,
                Some(u32::MAX - 1),
            ),
            (FaultCause::EncodingLimit, FaultStage::Next, None),
            (
                FaultCause::Trap(TrapReason::UnsupportedBuiltin),
                FaultStage::Next,
                Some(7),
            ),
        ]
        .map(|(cause, stage, site)| InitialFault {
            kind: FaultKind::new(cause, stage),
            site,
        })
    }

    #[test]
    fn every_end_reads_back() {
        let ends = [InitialEnd::Complete, InitialEnd::Stopped]
            .into_iter()
            .chain(faults().map(InitialEnd::Fault));
        for end in ends {
            assert_eq!(InitialEnd::from_code(end.to_code()), Some(end));
        }
    }

    #[test]
    fn every_judgment_reads_back() {
        let raised = faults().into_iter().flat_map(|fault| {
            [0, 5, MAX_INITIAL_CONSTRAINTS - 1].map(|index| InitialJudgment::Fault { index, fault })
        });
        for judgment in [InitialJudgment::Keep, InitialJudgment::Prune]
            .into_iter()
            .chain(raised)
        {
            assert_eq!(
                InitialJudgment::from_code(judgment.to_code()),
                Some(judgment)
            );
        }
    }

    #[test]
    fn a_word_no_walk_returns_is_refused() {
        // a site without a kind, a mark beside a fault, and an index where an end has none
        for code in [1 << 32, MARK | 2, 1 << INDEX_SHIFT | 2] {
            assert_eq!(InitialEnd::from_code(code), None, "{code:#x}");
        }
        for code in [1 << 32, MARK | 2, 1 << INDEX_SHIFT] {
            assert_eq!(InitialJudgment::from_code(code), None, "{code:#x}");
        }
    }
}
