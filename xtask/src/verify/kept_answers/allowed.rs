//! Reviewed stops that may replace an answer the baseline release gave
//!
//! An entry names one case, the engines and the ways to search, never the stop's words. It holds
//! only while its ground does, and it fails as stale once the case answers, so it must then be
//! removed

use std::fmt;

use super::record::{CaseId, Engine, Mode, Way};
use crate::verify::expected::TlcBug;

/// Every way that searches breadth-first and gives TLC's totals
const WITH_TOTALS: &[Way] = &[
    Way::Plain,
    Way::Table,
    Way::Fp128,
    Way::Compact,
    Way::Spill,
    Way::Checkpoint,
    Way::Continue,
];

/// The ways that answered a model which fails on an initial state, where there is no checkpoint
/// to resume
const OF_AN_INIT_ERROR: &[Way] = &[
    Way::Plain,
    Way::Table,
    Way::Fp128,
    Way::Compact,
    Way::Spill,
    Way::Checkpoint,
    Way::Continue,
    Way::Simulate,
    Way::Generate,
];

const EVERY_WAY: &[Way] = &[
    Way::Plain,
    Way::Table,
    Way::Fp128,
    Way::Compact,
    Way::Spill,
    Way::Checkpoint,
    Way::Recover,
    Way::Continue,
    Way::Dfid,
    Way::Simulate,
    Way::Generate,
];

pub(super) const ENTRIES: &[Entry] = &[
    Entry {
        case: "SetInternOrder",
        ground: Ground::JavaStringOrder {
            jit: OF_AN_INIT_ERROR,
            flip: Flip {
                from: "VARIABLE s",
                to: "yq == 0\nVARIABLE s",
                exits: (75, 0),
            },
        },
    },
    Entry {
        case: "SetInternOrderReverse",
        ground: Ground::JavaStringOrder {
            jit: EVERY_WAY,
            flip: Flip {
                from: "yq == 0\n",
                to: "",
                exits: (0, 75),
            },
        },
    },
    Entry {
        case: "FieldOrderReverse",
        ground: Ground::JavaStringOrder {
            jit: EVERY_WAY,
            flip: Flip {
                from: "VARIABLE x",
                to: "aaaField == 0\nVARIABLE x",
                exits: (0, 75),
            },
        },
    },
    Entry {
        case: "FieldImport",
        ground: Ground::JavaStringOrder {
            jit: EVERY_WAY,
            flip: Flip {
                from: "EXTENDS FieldImportParent",
                to: "EXTENDS FieldImportParent\naaa == 0",
                exits: (0, 75),
            },
        },
    },
    Entry {
        case: "SetSymbolOrder",
        ground: Ground::JavaStringOrder {
            jit: EVERY_WAY,
            flip: Flip {
                from: "\"-\"",
                to: "\"zq\"",
                exits: (0, 75),
            },
        },
    },
    Entry {
        case: "SetSymbolOrderStop",
        ground: Ground::JavaStringOrder {
            jit: OF_AN_INIT_ERROR,
            flip: Flip {
                from: "\"[\"",
                to: "\"zq\"",
                exits: (75, 0),
            },
        },
    },
    Entry {
        case: "MapClashCmpBool",
        ground: Ground::InitErrorTotals { ways: WITH_TOTALS },
    },
    Entry {
        case: "MapClashCmpModel",
        ground: Ground::InitErrorTotals { ways: WITH_TOTALS },
    },
    Entry {
        case: "MapCmpErrCmpInt",
        ground: Ground::InitErrorTotals { ways: WITH_TOTALS },
    },
    Entry {
        case: "ViewPass",
        ground: Ground::TlcBug {
            bug: TlcBug::ViewLiveness,
            ways: &[Way::Plain, Way::Table, Way::Fp128],
        },
    },
    Entry {
        case: "ActionConstraintIntOverflow",
        ground: Ground::IntegerPolicy {
            stops: &[Way::Plain, Way::Table, Way::Fp128],
            passes: &[],
        },
    },
    Entry {
        case: "ConstraintIntOverflow",
        ground: Ground::IntegerPolicy {
            stops: &[Way::Plain, Way::Table, Way::Fp128],
            passes: &[],
        },
    },
    Entry {
        case: "BadView",
        ground: Ground::RebuildError {
            ways: &[Way::Continue],
        },
    },
    Entry {
        case: "F22",
        ground: Ground::IntegerPolicy {
            stops: EVERY_WAY,
            passes: &[Way::Dfid, Way::Simulate, Way::Generate],
        },
    },
];

#[derive(Clone, Copy, Debug)]
pub(super) struct Entry {
    pub case: &'static str,
    pub ground: Ground,
}

/// Why the stop is right, with the ways it covers
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Ground {
    /// Which of two comparisons TLC makes first depends on the order in which its Java met the
    /// model's strings. Only the forced JIT may stop: the interpreter knows that order, so the
    /// default engine and the interpreter must give TLC's answer
    JavaStringOrder { jit: &'static [Way], flip: Flip },
    /// TLC's totals after an error on an initial state depend on the exception its second pass
    /// meets, and the baseline's were wrong. Covers every engine
    InitErrorTotals { ways: &'static [Way] },
    /// TLC's answer, which the baseline gave too, is a documented bug's. Covers every engine
    TlcBug { bug: TlcBug, ways: &'static [Way] },
    /// TLC and the baseline gave an error at the end of 32 bits, where the build goes on to the
    /// end of 64. Covers every engine. The ways of `passes` end at their own bound before that,
    /// and may find no violation
    IntegerPolicy {
        stops: &'static [Way],
        passes: &'static [Way],
    },
    /// TLC met its error only while it found the states of a trace again, which the search never
    /// evaluates. The build gives the failure of TLC's plain search, with a trace TLC replayed
    RebuildError { ways: &'static [Way] },
}

/// An edit of the module's text that changes TLC's exit code and not what the model means
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Flip {
    /// Replaced wherever it occurs
    pub from: &'static str,
    pub to: &'static str,
    /// TLC's exit codes before and after
    pub exits: (i32, i32),
}

impl Entry {
    pub fn covers(&self, case: &CaseId, mode: Mode) -> bool {
        let covered = match self.ground {
            Ground::JavaStringOrder { jit, .. } => {
                mode.engine() == Engine::Jit && jit.contains(&mode.way())
            }
            Ground::InitErrorTotals { ways }
            | Ground::TlcBug { ways, .. }
            | Ground::RebuildError { ways } => ways.contains(&mode.way()),
            Ground::IntegerPolicy { stops, .. } => stops.contains(&mode.way()),
        };
        covered && case.to_string() == self.case
    }

    /// Whether the default engine may answer from the interpreter, as the compiled model stops
    pub fn sends_to_interp(&self, case: &CaseId, mode: Mode) -> bool {
        match self.ground {
            Ground::JavaStringOrder { jit, .. } => {
                mode.engine() != Engine::Jit
                    && jit.contains(&mode.way())
                    && case.to_string() == self.case
            }
            Ground::InitErrorTotals { .. }
            | Ground::TlcBug { .. }
            | Ground::IntegerPolicy { .. }
            | Ground::RebuildError { .. } => false,
        }
    }

    /// Whether a run may end at its own bound without a violation, where TLC gave an error
    pub fn may_pass(&self, mode: Mode) -> bool {
        match self.ground {
            Ground::IntegerPolicy { passes, .. } => passes.contains(&mode.way()),
            Ground::JavaStringOrder { .. }
            | Ground::InitErrorTotals { .. }
            | Ground::TlcBug { .. }
            | Ground::RebuildError { .. } => false,
        }
    }
}

impl Ground {
    /// The document that states the rule, and its words
    pub fn rule(self) -> (&'static str, &'static str) {
        match self {
            Self::JavaStringOrder { .. } => ("docs/cli.md", "TLC orders strings by first use"),
            Self::InitErrorTotals { .. } => (
                "docs/tlc-compatibility.md",
                "Totals after an error checking an initial state",
            ),
            Self::TlcBug { .. } => (
                "docs/tlc-compatibility.md",
                "Stop without an answer because",
            ),
            Self::RebuildError { .. } => (
                "docs/tlc-compatibility.md",
                "Under `-continue` TLC reports that error",
            ),
            Self::IntegerPolicy { .. } => (
                "docs/tlc-compatibility.md",
                "A result outside this range stops the check without an answer",
            ),
        }
    }
}

impl fmt::Display for Ground {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::JavaStringOrder { .. } => f.write_str("the order of Java's strings"),
            Self::InitErrorTotals { .. } => f.write_str("totals after an initial state's error"),
            Self::TlcBug { bug, .. } => write!(f, "TLC's {bug} bug"),
            Self::IntegerPolicy { .. } => f.write_str("the integer policy"),
            Self::RebuildError { .. } => f.write_str("TLC's error while it rebuilds a trace"),
        }
    }
}
