//! The one owner of how a plain search's buffers grow, and of what a stopped search does next.
//!
//! [`Buffers`] holds the sizes of the visited table and the frontiers with their limits.
//! [`Buffers::next`] reads a stop: the order is pause, lost frontier states, full table, end.
//! A growth the device has no memory for fixes that buffer at its size, so no later stop asks
//! for it again.

use warpspec_lir::meta::ModelMeta;

use super::{BfsControl, BfsDevice, BfsStats, PlainConfig};
use crate::abi::{ERR_FRONTIER_FULL, ERR_TABLE_FULL, STOP_PAUSE};
use crate::error::{CapacityKind, SearchError};

/// Refuses frontier sizes no search on `engine` can start with: `first` states, growing to
/// at most `max`, where the engine's kernels count at most `limit`. An impossible size is a
/// capacity the engine lacks, so it declines the same way on every engine
pub fn check_frontier(
    engine: &str,
    (first, max): (u64, u64),
    limit: Option<u64>,
) -> Result<(), SearchError> {
    let most = limit.unwrap_or(u64::MAX);
    if (1..=max).contains(&first) && max <= most {
        return Ok(());
    }
    let range = limit.map_or("at least 1 state".into(), |n| format!("1 to {n} states"));
    Err(SearchError::Capacity(format!(
        "the {engine} frontier holds {range}, so it cannot start at {first} and grow to {max}"
    )))
}

/// The sizes a growth from `from` to `to` tries, largest first: `to`, then halving it while
/// it is still more than `from`, so a GPU without memory for the whole step still takes a
/// smaller one before the search stops growing.
pub fn growth_sizes(from: u64, to: u64) -> impl Iterator<Item = u64> {
    std::iter::successors(Some(to), |&s| Some(s / 2)).take_while(move |&s| s > from)
}

/// The first of `sizes` whose buffers `alloc` finds memory for, with them, or `None` when
/// none fits; `alloc` answers `Ok(None)` for a size the GPU has no memory for.
pub fn first_fit<T, E>(
    sizes: impl IntoIterator<Item = u64>,
    mut alloc: impl FnMut(u64) -> Result<Option<T>, E>,
) -> Result<Option<(u64, T)>, E> {
    for size in sizes {
        if let Some(b) = alloc(size)? {
            return Ok(Some((size, b)));
        }
    }
    Ok(None)
}

/// A buffer's entries and the most it may grow to.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Growable {
    size: u64,
    max: u64,
}

impl Growable {
    fn can_grow(self) -> bool {
        self.size < self.max
    }

    /// Takes the size a growth reached, or fixes the buffer when the device had room for none.
    /// Returns the size it grew from.
    fn settle(&mut self, grown: Option<u64>) -> Option<u64> {
        match grown {
            Some(to) => Some(std::mem::replace(&mut self.size, to)),
            None => {
                self.max = self.size;
                None
            }
        }
    }
}

/// What the plain search does once its control words say it stopped.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Next {
    /// The step paused before a level: grow the table, the frontiers, or both, then go on.
    Grow { table: bool, frontier: bool },
    /// A level ended the search, unless a larger buffer lets it run again.
    Ended(Recovery),
}

/// What a level that ended the search calls for, by its error bits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Recovery {
    /// Nothing: the search is over, with or without an error.
    None,
    /// The table filled mid-level: grow it and run the level again.
    Refill,
    /// A frontier overflowed, losing states the table holds: start over with larger ones.
    Restart,
}

/// The sizes of a plain search's visited table and frontiers, and when each grows.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Buffers {
    table: Growable,
    frontier: Growable,
    grow_load: f64,
    fourfold_below: u64,
}

impl Buffers {
    /// The sizes `cfg` asks for, the frontier large enough for the model's `n_init` initial
    /// states, or None when its limit is below them.
    pub(super) fn new(cfg: &PlainConfig, n_init: u64) -> Option<Self> {
        (n_init <= cfg.max_frontier).then_some(Self {
            table: Growable {
                size: cfg.slots,
                max: cfg.max_slots,
            },
            frontier: Growable {
                size: cfg.frontier.max(n_init),
                max: cfg.max_frontier,
            },
            grow_load: cfg.grow_load,
            fourfold_below: cfg.fourfold_below,
        })
    }

    /// The table's slots.
    pub(super) fn slots(&self) -> u64 {
        self.table.size
    }

    /// The states a frontier holds.
    pub(super) fn frontier(&self) -> u64 {
        self.frontier.size
    }

    pub(super) fn table_can_grow(&self) -> bool {
        self.table.can_grow()
    }

    /// The states the table holds before the search pauses to grow it: none for a table that
    /// cannot grow, or that grows only once it is full (`grow_load >= 1.0`).
    pub(super) fn grow_at(&self) -> u64 {
        if !self.table.can_grow() || self.grow_load >= 1.0 {
            u64::MAX
        } else if (self.grow_load - 0.5).abs() < f64::EPSILON {
            self.table.size / 2
        } else {
            (self.grow_load * self.table.size as f64) as u64
        }
    }

    /// The states a frontier takes a level to before the search pauses to grow it, a quarter,
    /// so that a level up to four times wider than the last still fits; none for a frontier
    /// that cannot grow.
    pub(super) fn front_at(&self) -> u64 {
        if self.frontier.can_grow() {
            (self.frontier.size / 4).max(1)
        } else {
            u64::MAX
        }
    }

    /// The slots the table grows toward: fourfold while it is small, since each growth pauses
    /// the search, then twofold, past which a fourfold table may be far more than the model
    /// needs.
    fn table_target(&self) -> u64 {
        let by = if self.table.size < self.fourfold_below {
            4
        } else {
            2
        };
        self.table.size.saturating_mul(by).min(self.table.max)
    }

    /// The states a frontier grows toward, fourfold.
    fn frontier_target(&self) -> u64 {
        self.frontier.size.saturating_mul(4).min(self.frontier.max)
    }

    /// What the search does after stopping with control words `ctl` and stats `st`.
    pub(super) fn next(&self, ctl: &BfsControl, st: &BfsStats) -> Next {
        if ctl.stopped == STOP_PAUSE {
            return Next::Grow {
                table: st.added >= self.grow_at(),
                frontier: ctl.n >= self.front_at(),
            };
        }
        Next::Ended(self.after_errors(st.err))
    }

    /// What the search does after a level that left the error bits `err`. Capacity outranks
    /// every failure of the level: a state lost from the frontier, or dropped by a full table
    /// unchecked, leaves each of them provisional until the level runs with room.
    pub(super) fn after_errors(&self, err: u64) -> Recovery {
        if err & ERR_FRONTIER_FULL != 0 {
            if self.frontier.can_grow() {
                Recovery::Restart
            } else {
                Recovery::None
            }
        } else if err & ERR_TABLE_FULL != 0 && self.table.can_grow() {
            Recovery::Refill
        } else {
            Recovery::None
        }
    }

    /// Grows the table, which holds `added` states. Returns the slots it grew from and the GPU
    /// seconds the rehash took, or None when the device has no memory for a larger one.
    pub(super) fn grow_table<D: BfsDevice>(
        &mut self,
        dev: &D,
        state: &mut D::State,
        added: u64,
    ) -> Result<Option<(u64, f64)>, D::Error> {
        let grown = dev.grow_table(state, self.table_target(), added)?;
        let from = self.table.settle(grown.map(|(to, _)| to));
        Ok(from.zip(grown.map(|(_, gpu_s)| gpu_s)))
    }

    /// Grows both frontiers in place, keeping the `n` states of `front[cur]`. Returns the size
    /// they grew from, or None when the device has no memory for larger ones.
    pub(super) fn grow_frontier<D: BfsDevice>(
        &mut self,
        dev: &D,
        state: &mut D::State,
        cur: usize,
        n: u64,
    ) -> Result<Option<u64>, D::Error> {
        let grown = dev.grow_frontier(state, self.frontier_target(), cur, n)?;
        Ok(self.frontier.settle(grown))
    }

    /// Replaces `state` with a fresh search's, its frontiers larger and its table as large as
    /// it grew. The old buffers go first, to make room. Returns the new state and the size the
    /// frontiers grew from, or None when the device has no memory for larger ones.
    pub(super) fn restart<D: BfsDevice>(
        &mut self,
        dev: &D,
        state: D::State,
        meta: &ModelMeta,
    ) -> Result<Option<(D::State, u64)>, D::Error> {
        drop(state);
        let from = self.frontier.size;
        let sizes = growth_sizes(from, self.frontier_target());
        let fit = first_fit(sizes, |frontier| {
            match dev.init_state(self.table.size, frontier, meta) {
                Ok(state) => Ok(Some(state)),
                Err(e) if D::is_capacity_error(&e) => Ok(None),
                Err(e) => Err(e),
            }
        })?;
        Ok(fit.map(|(to, fresh)| {
            self.frontier.size = to;
            (fresh, from)
        }))
    }
}

/// The error of a search whose frontier limit is below the model's initial states.
pub(super) fn init_overflow<D: BfsDevice>() -> D::Error {
    D::capacity_limit_error(
        CapacityKind::FrontierOverflow,
        "frontier smaller than Init".into(),
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::abi::{ERR_DEADLOCK, ERR_ENCODING, ERR_INVARIANT, STOP_DONE};
    use crate::bfs::MAX_SLOTS;

    fn buffers(table: (u64, u64), frontier: (u64, u64)) -> Buffers {
        let sized = |(size, max)| Growable { size, max };
        Buffers {
            table: sized(table),
            frontier: sized(frontier),
            grow_load: 0.5,
            fourfold_below: 1 << 26,
        }
    }

    fn free() -> Buffers {
        buffers((1 << 22, MAX_SLOTS), (1 << 20, 1 << 30))
    }

    #[test]
    fn tables_grow_fourfold_then_twofold_up_to_their_limit() {
        for (size, max, to) in [
            (1000, MAX_SLOTS, 4000),
            (1 << 22, MAX_SLOTS, 1 << 24),
            (1 << 22, 3 << 22, 3 << 22),
            (1 << 25, MAX_SLOTS, 1 << 27),
            (1 << 26, MAX_SLOTS, 1 << 27),
            (1 << 31, MAX_SLOTS, MAX_SLOTS),
            (MAX_SLOTS, MAX_SLOTS, MAX_SLOTS),
        ] {
            assert_eq!(buffers((size, max), (1, 1)).table_target(), to, "{size}");
        }
        assert_eq!(free().grow_at(), 1 << 21);
        assert_eq!(buffers((1, 4), (1, 1)).grow_at(), 0);
        let fixed = buffers((1 << 22, 1 << 22), (1, 1));
        assert_eq!(fixed.grow_at(), u64::MAX, "a fixed table never pauses");
        for (grow_load, at) in [(0.25, 1 << 20), (1.0, u64::MAX), (2.0, u64::MAX)] {
            let loaded = Buffers {
                grow_load,
                ..free()
            };
            assert_eq!(loaded.grow_at(), at, "{grow_load}");
        }
    }

    #[test]
    fn frontiers_grow_fourfold_once_a_level_reaches_a_quarter() {
        for (size, max, at, to) in [
            (1 << 20, 1 << 30, 1 << 18, 1 << 22),
            (1 << 29, 1 << 30, 1 << 27, 1 << 30),
            (1 << 20, 1 << 20, u64::MAX, 1 << 20),
            (2, 8, 1, 8),
        ] {
            let b = buffers((1, 1), (size, max));
            assert_eq!((b.front_at(), b.frontier_target()), (at, to), "{size}");
        }
    }

    #[test]
    fn a_growth_halves_its_step_and_a_failed_one_fixes_the_size() {
        assert_eq!(
            growth_sizes(1 << 22, 1 << 24).collect::<Vec<_>>(),
            [1 << 24, 1 << 23]
        );
        let mut table = Growable { size: 4, max: 64 };
        assert_eq!(table.settle(Some(8)), Some(4));
        assert_eq!(table, Growable { size: 8, max: 64 });
        assert_eq!(table.settle(None), None);
        assert_eq!(table, Growable { size: 8, max: 8 });
        assert!(!table.can_grow());
    }

    #[test]
    fn a_paused_search_grows_what_reached_its_threshold() {
        for (n, added, table, frontier) in [
            (10, 1 << 21, true, false),
            (1 << 18, 5, false, true),
            (1 << 19, 1 << 22, true, true),
        ] {
            let ctl = BfsControl {
                n,
                stopped: STOP_PAUSE,
                ..Default::default()
            };
            let st = BfsStats {
                added,
                ..Default::default()
            };
            assert_eq!(free().next(&ctl, &st), Next::Grow { table, frontier });
        }
    }

    /// Every mix of a full table, a full frontier and a failure, with each buffer free or fixed
    #[test]
    fn capacity_outranks_failures_while_its_buffer_can_grow() {
        let ctl = BfsControl {
            stopped: STOP_DONE,
            ..Default::default()
        };
        for failure in [0, ERR_INVARIANT, ERR_DEADLOCK, ERR_ENCODING] {
            for (full, table, frontier, recovery) in [
                (0, true, true, Recovery::None),
                (ERR_TABLE_FULL, true, true, Recovery::Refill),
                (ERR_TABLE_FULL, true, false, Recovery::Refill),
                (ERR_TABLE_FULL, false, true, Recovery::None),
                (ERR_FRONTIER_FULL, true, true, Recovery::Restart),
                (ERR_FRONTIER_FULL, true, false, Recovery::None),
                (
                    ERR_FRONTIER_FULL | ERR_TABLE_FULL,
                    false,
                    true,
                    Recovery::Restart,
                ),
                (
                    ERR_FRONTIER_FULL | ERR_TABLE_FULL,
                    true,
                    true,
                    Recovery::Restart,
                ),
                (
                    ERR_FRONTIER_FULL | ERR_TABLE_FULL,
                    true,
                    false,
                    Recovery::None,
                ),
            ] {
                let max = |free| if free { 128 } else { 16 };
                let b = buffers((16, max(table)), (16, max(frontier)));
                let st = BfsStats {
                    added: 9,
                    err: full | failure,
                    ..Default::default()
                };
                let why = format!("{full:#x} {failure:#x} {table} {frontier}");
                assert_eq!(b.next(&ctl, &st), Next::Ended(recovery), "{why}");
            }
        }
    }
}
