//! How much a check's storage options let a search keep.
//!
//! [`Room::of`] reads the options once. The interpreter's limits, the hint of a search that
//! reached one and the report's `storage` all come from the [`Room`] it makes
use std::num::NonZeroU64;

use warpspec_abi::CapacityKind;
use warpspec_host::{Memory, MemorySnapshot};
use warpspec_interp::{self as interp, Stop};

use crate::runner::storage::{Storage, Table as Keys};

/// An option that says how a search keeps its states
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum StorageOption {
    Slots,
    Compact,
    Frontier,
    /// `--spill` with no `--spill-ram`
    Spill,
    SpillRam,
    AutoRam,
}

impl StorageOption {
    pub(crate) fn flag(self) -> &'static str {
        match self {
            Self::Slots => "--slots",
            Self::Compact => "--compact",
            Self::Frontier => "--frontier",
            Self::Spill => "--spill",
            Self::SpillRam => "--spill-ram",
            Self::AutoRam => "--auto-ram",
        }
    }
}

/// The least resident memory an option that states bytes holds the interpreter to. Every engine
/// takes 20 to 37 MiB before it keeps a state, so `--spill-ram 0` would admit no search
const FLOOR: u64 = 64 << 20;

/// What a limit counts
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Counts {
    /// The states of the whole search
    States,
    /// The new states of one level
    LevelStates,
    /// The new states one state steps to
    ExpansionStates,
    /// Resident memory the search adds
    Bytes,
}

impl Counts {
    pub(crate) fn as_wire(self) -> &'static str {
        match self {
            Self::States => "states",
            Self::LevelStates => "level_states",
            Self::ExpansionStates => "expansion_states",
            Self::Bytes => "bytes",
        }
    }
}

/// The most one option lets a search keep
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Bound {
    pub(crate) option: StorageOption,
    pub(crate) counts: Counts,
    pub(crate) most: u64,
}

impl Bound {
    /// What lets a search go on that the interpreter stopped at this limit
    fn hint(self) -> String {
        let Self {
            option,
            counts,
            most,
        } = self;
        let flag = option.flag();
        match counts {
            Counts::States => format!("{flag} allows {most} states. Raise {flag}."),
            Counts::LevelStates => {
                format!("{flag} allows {most} new states per level. Raise {flag}.")
            }
            Counts::ExpansionStates => {
                format!("{flag} allows {most} new states per expanded state. Raise {flag}.")
            }
            Counts::Bytes => {
                let raise = match option {
                    StorageOption::Spill => StorageOption::SpillRam.flag(),
                    StorageOption::SpillRam
                    | StorageOption::AutoRam
                    | StorageOption::Slots
                    | StorageOption::Compact
                    | StorageOption::Frontier => flag,
                };
                let most = most >> 20;
                format!(
                    "{flag} allows {most} MiB. The interpreter keeps whole states in memory and \
                     writes no file. Raise {raise}."
                )
            }
        }
    }
}

/// The bytes an option gives the search
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Budget {
    bytes: u64,
    option: StorageOption,
}

/// How much a check's storage options let a search keep, whichever engine runs it
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct Room {
    limits: interp::Room,
    budget: Option<Budget>,
}

impl Room {
    /// The room `storage` leaves. A compact set that spills has no size of its own
    pub(super) fn of(storage: &Storage) -> Self {
        let spills = matches!(storage.memory, Memory::Spill { .. });
        let (compact, slots) = match (storage.table, spills) {
            (Keys::Compact(buckets), false) => (
                Some(buckets.capacity()),
                storage.slots.map(interp::Slots::Level),
            ),
            (Keys::Compact(_), true) => (None, storage.slots.map(interp::Slots::Expansion)),
            (Keys::Automatic | Keys::Exact | Keys::Wide, _) => {
                (None, storage.slots.map(interp::Slots::Search))
            }
        };
        let budget = |bytes, option| Budget { bytes, option };
        let budget = match storage.memory {
            Memory::Automatic => None,
            Memory::AutoRam(ram) => Some(budget(ram, StorageOption::AutoRam)),
            Memory::Spill { ram: Some(ram), .. } => Some(budget(ram, StorageOption::SpillRam)),
            Memory::Spill { ram: None, .. } => MemorySnapshot::capture()
                .half()
                .map(|half| budget(half, StorageOption::Spill)),
        };
        Self {
            limits: interp::Room {
                slots,
                compact,
                frontier: storage.frontier,
                growth: budget.map(|b| b.bytes.max(FLOOR)),
            },
            budget,
        }
    }

    /// This room for a spec whose checks no fixed table bounds
    pub(super) fn past_table(mut self) -> Self {
        self.limits.slots = match self.limits.slots {
            Some(interp::Slots::Search(_)) | None => None,
            Some(slots @ (interp::Slots::Level(_) | interp::Slots::Expansion(_))) => Some(slots),
        };
        self
    }

    pub(crate) fn limits(self) -> interp::Room {
        self.limits
    }

    /// The option whose bytes a compiled search keeps to by writing files
    pub(crate) fn spills_for(self) -> Option<StorageOption> {
        self.budget.map(|budget| budget.option)
    }

    /// Each option's limit on the interpreter
    pub(crate) fn interpreted(self) -> Vec<Bound> {
        self.bounds(self.limits.growth)
    }

    /// Each option's limit on a compiled search, which writes files where it has more
    pub(crate) fn compiled(self) -> Vec<Bound> {
        self.bounds(self.budget.map(|budget| budget.bytes))
    }

    fn bounds(self, bytes: Option<u64>) -> Vec<Bound> {
        let interp::Room {
            slots,
            compact,
            frontier,
            growth: _,
        } = self.limits;
        let bound = |option, counts, most: NonZeroU64| Bound {
            option,
            counts,
            most: most.get(),
        };
        let compact = compact.map(|n| bound(StorageOption::Compact, Counts::States, n));
        let slots = slots.map(|slots| match slots {
            interp::Slots::Search(n) => bound(StorageOption::Slots, Counts::States, n),
            interp::Slots::Level(n) => bound(StorageOption::Slots, Counts::LevelStates, n),
            interp::Slots::Expansion(n) => bound(StorageOption::Slots, Counts::ExpansionStates, n),
        });
        let frontier = frontier.map(|n| bound(StorageOption::Frontier, Counts::LevelStates, n));
        let bytes = self.budget.zip(bytes).map(|(budget, most)| Bound {
            option: budget.option,
            counts: Counts::Bytes,
            most,
        });
        [compact, slots, frontier, bytes]
            .into_iter()
            .flatten()
            .collect()
    }

    /// What lets the interpreter go on where it stopped with `stop` at the end of this room
    pub(super) fn hint(self, stop: &Stop) -> Option<String> {
        let reached = match stop {
            Stop::Startup { stop, .. } => return self.hint(stop),
            Stop::Full(CapacityKind::TableFull, _) => StorageOption::Slots,
            Stop::Full(CapacityKind::CompactSetFull, _) => StorageOption::Compact,
            Stop::Full(CapacityKind::FrontierFull, _) => StorageOption::Frontier,
            Stop::Memory(_) => self.spills_for()?,
            Stop::Full(CapacityKind::FrontierOverflow | CapacityKind::CandidateOverflow, _)
            | Stop::Limit(_)
            | Stop::Paused(_)
            | Stop::MaybeEval(_)
            | Stop::Unsupported(_)
            | Stop::Fault(_)
            | Stop::InvariantLevel { .. }
            | Stop::Tautology
            | Stop::Spec(_)
            | Stop::NumberTooBig { .. }
            | Stop::OversizedCfgSet(_)
            | Stop::Config(_)
            | Stop::ConfigFile(..)
            | Stop::MissingNext
            | Stop::ConstantCheck { .. } => return None,
        };
        let bounds = self.interpreted();
        let bound = bounds.iter().find(|bound| bound.option == reached);
        bound.map(|bound| bound.hint())
    }
}
