//! TLC state levels during nested enumeration, checking and recovery

use std::cell::Cell;

use super::Machine;

/// Both state levels move together, including when a callback returns early
#[derive(Clone, Copy, Default)]
pub(super) struct Levels {
    current: u64,
    next: Option<u64>,
}

#[must_use = "dropping the scope restores both state levels"]
pub(crate) struct LevelScope<'a> {
    active: &'a Cell<Levels>,
    saved: Levels,
}

impl Drop for LevelScope<'_> {
    fn drop(&mut self) {
        self.active.set(self.saved);
    }
}

/// Where an action walk resumes after a nested evaluation
#[derive(Clone, Copy)]
pub(crate) struct Callback(u64);

impl Callback {
    /// No state is active outside the partial Init predicate
    pub(crate) const INIT: Self = Self(0);
}

impl Machine<'_> {
    pub(crate) fn level(&self) -> u64 {
        self.search.levels.get().current
    }

    pub(crate) fn next_state_level(&self) -> u64 {
        let levels = self.search.levels.get();
        levels.next.unwrap_or_else(|| levels.current + 1)
    }

    fn enter_levels(&self, current: u64, next: Option<u64>) -> LevelScope<'_> {
        let active = &self.search.levels;
        LevelScope {
            active,
            saved: active.replace(Levels { current, next }),
        }
    }

    /// A search check reads a state, never an enclosing witness's next-state buffer
    pub(crate) fn at_level(&self, level: u64) -> LevelScope<'_> {
        self.enter_levels(level, None)
    }

    /// An action constraint sees the level and Trace of the parent, not its candidate
    pub(crate) fn with_parent<T>(&self, candidate: u64, f: impl FnOnce() -> T) -> T {
        let _level = self.at_level(candidate.saturating_sub(1));
        if !self.prog.uses_trace {
            return f();
        }
        let prefix = &self.search.trace_prefix;
        let last = prefix.borrow_mut().as_mut().and_then(Vec::pop);
        let result = f();
        if let Some(record) = last
            && let Some(path) = prefix.borrow_mut().as_mut()
        {
            path.push(record);
        }
        result
    }

    pub(crate) fn with_levels<T>(&self, cur: u64, next: Option<u64>, f: impl FnOnce() -> T) -> T {
        let _scope = self.enter_levels(cur, next);
        f()
    }

    /// Both the partial initial state and TLCState.Empty start at one. Init control
    /// masks them only for a direct TLCGet, not for nested witnesses
    pub(crate) fn with_init<T>(&self, f: impl FnOnce() -> T) -> T {
        self.with_levels(1, Some(1), f)
    }

    pub(crate) fn with_witness<T>(&self, f: impl FnOnce() -> T) -> T {
        self.with_levels(self.level(), Some(1), f)
    }

    /// The left action starts with a copy of the source state
    pub(crate) fn with_intermediate<T>(&self, f: impl FnOnce() -> T) -> T {
        self.with_levels(self.level(), Some(self.level()), f)
    }

    /// StateVec.addElement advances the next buffer for later choices of the left action
    pub(crate) fn collected_intermediate(&self) {
        let current = self.level();
        self.search.levels.set(Levels {
            current,
            next: Some(current + 1),
        });
    }

    /// The right action starts one step deeper but still targets the outer successor
    pub(crate) fn with_intermediate_source<T>(&self, f: impl FnOnce() -> T) -> T {
        self.with_levels(self.level() + 1, Some(self.next_state_level()), f)
    }

    pub(crate) fn callback(&self) -> Callback {
        Callback(self.level())
    }

    pub(crate) fn in_callback<T>(&self, callback: Callback, f: impl FnOnce() -> T) -> T {
        self.with_levels(callback.0, None, f)
    }
}
