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

const fn java_string_order(case: &'static str, jit: &'static [Way], flip: Flip) -> Entry {
    Entry {
        case,
        ground: Ground::JavaStringOrder { jit, flip },
    }
}

const fn init_error_totals(case: &'static str) -> Entry {
    Entry {
        case,
        ground: Ground::InitErrorTotals { ways: WITH_TOTALS },
    }
}

pub(super) const ENTRIES: &[Entry] = &[
    java_string_order(
        "SetInternOrder",
        OF_AN_INIT_ERROR,
        Flip {
            from: "VARIABLE s",
            to: "yq == 0\nVARIABLE s",
            exits: (75, 0),
        },
    ),
    java_string_order(
        "SetInternOrderReverse",
        EVERY_WAY,
        Flip {
            from: "yq == 0\n",
            to: "",
            exits: (0, 75),
        },
    ),
    java_string_order(
        "FieldOrderReverse",
        EVERY_WAY,
        Flip {
            from: "VARIABLE x",
            to: "aaaField == 0\nVARIABLE x",
            exits: (0, 75),
        },
    ),
    java_string_order(
        "FieldImport",
        EVERY_WAY,
        Flip {
            from: "EXTENDS FieldImportParent",
            to: "EXTENDS FieldImportParent\naaa == 0",
            exits: (0, 75),
        },
    ),
    java_string_order(
        "SetSymbolOrder",
        EVERY_WAY,
        Flip {
            from: "\"-\"",
            to: "\"zq\"",
            exits: (0, 75),
        },
    ),
    java_string_order(
        "SetSymbolOrderStop",
        OF_AN_INIT_ERROR,
        Flip {
            from: "\"[\"",
            to: "\"zq\"",
            exits: (75, 0),
        },
    ),
    init_error_totals("MapClashCmpBool"),
    init_error_totals("MapClashCmpModel"),
    init_error_totals("MapCmpErrCmpInt"),
    Entry {
        case: "ViewPass",
        ground: Ground::TlcBug {
            bug: TlcBug::ViewLiveness,
            ways: &[Way::Plain, Way::Table, Way::Fp128],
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
    fn matches(&self, case: &CaseId, mode: Mode) -> bool {
        self.ground.ways().contains(&mode.way()) && case.to_string() == self.case
    }

    pub fn covers(&self, case: &CaseId, mode: Mode) -> bool {
        let engine_ok = match self.ground {
            Ground::JavaStringOrder { .. } => mode.engine() == Engine::Jit,
            Ground::InitErrorTotals { .. } | Ground::TlcBug { .. } => true,
        };
        engine_ok && self.matches(case, mode)
    }

    /// Whether the default engine may answer from the interpreter, as the compiled model stops
    pub fn sends_to_interp(&self, case: &CaseId, mode: Mode) -> bool {
        let engine_ok = match self.ground {
            Ground::JavaStringOrder { .. } => mode.engine() != Engine::Jit,
            Ground::InitErrorTotals { .. } | Ground::TlcBug { .. } => false,
        };
        engine_ok && self.matches(case, mode)
    }
}

impl Ground {
    /// The ways to search that this ground applies to
    fn ways(self) -> &'static [Way] {
        match self {
            Self::JavaStringOrder { jit, .. } => jit,
            Self::InitErrorTotals { ways } | Self::TlcBug { ways, .. } => ways,
        }
    }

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
        }
    }
}

impl fmt::Display for Ground {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::JavaStringOrder { .. } => f.write_str("the order of Java's strings"),
            Self::InitErrorTotals { .. } => f.write_str("totals after an initial state's error"),
            Self::TlcBug { bug, .. } => write!(f, "TLC's {bug} bug"),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn way_sets_nest_and_cover_every_mode_way() {
        for way in WITH_TOTALS {
            assert!(OF_AN_INIT_ERROR.contains(way));
        }
        for way in OF_AN_INIT_ERROR {
            assert!(EVERY_WAY.contains(way));
        }
        for mode in Mode::ALL {
            assert!(EVERY_WAY.contains(&mode.way()));
        }
    }
}
