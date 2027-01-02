//! What a stretch of a search used of the run's shared state

use std::collections::BTreeSet;

use super::Line;

#[derive(Debug, Default)]
pub(crate) struct Used {
    pub(crate) lines: Vec<Line>,
    pub(crate) reads: BTreeSet<i64>,
    pub(crate) writes: BTreeSet<i64>,
    /// The registers a CONSTRAINT or another check read or wrote
    pub(crate) checked: BTreeSet<i64>,
}

impl Used {
    /// Whether it used nothing
    pub(crate) fn is_empty(&self) -> bool {
        self.lines.is_empty() && self.reads.is_empty() && self.writes.is_empty()
    }

    /// Notes a read of register `key`, by a check where `unnumbered`
    pub(super) fn read(&mut self, unnumbered: bool, key: i64) {
        self.reads.insert(key);
        self.note_check(unnumbered, key);
    }

    /// Notes a write of register `key`, by a check where `unnumbered`
    pub(super) fn wrote(&mut self, unnumbered: bool, key: i64) {
        self.writes.insert(key);
        self.note_check(unnumbered, key);
    }

    fn note_check(&mut self, unnumbered: bool, key: i64) {
        if unnumbered {
            self.checked.insert(key);
        }
    }
}
