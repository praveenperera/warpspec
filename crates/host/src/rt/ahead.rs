//! What a compiled walk does before TLC would. A depth-first search generates every successor of
//! an action and then checks them one by one, while a walk runs the CONSTRAINT of a successor, and
//! the invariants of one it prunes, as it builds it. Their prints wait here until the search
//! checks that successor. Their register writes cannot wait, as a later one may read them, so an
//! operation that TLC makes first and that shares a register with them has no right answer

use std::collections::VecDeque;

use super::{Line, RegisterFile};

/// The checks a walk ran ahead of the operations TLC makes before them
#[derive(Default)]
pub(super) struct Ahead {
    /// Whether the search checks successors now, or still generates them
    checking: bool,
    /// What the checks since the last successor did
    now: Checks,
    /// What the checks of each successor the search has yet to check did
    waiting: VecDeque<Checks>,
    /// An operation shared a register with a check that TLC makes after it
    collided: bool,
}

#[derive(Default)]
struct Checks {
    lines: Vec<Line>,
    read: Vec<i64>,
    /// The registers written, each beside its value before the first write
    wrote: Vec<(i64, Option<i64>)>,
}

impl Checks {
    fn put_back(self, registers: &mut RegisterFile) {
        for (key, before) in self.wrote {
            match before {
                Some(value) => registers.insert(key, value),
                None => registers.remove(&key),
            };
        }
    }
}

/// One use of a register
#[derive(Clone, Copy)]
pub(super) enum Use {
    Read,
    Write { before: Option<i64> },
}

impl Ahead {
    /// Records the use of register `key`, by a check where `unnumbered`, which every check is and
    /// no operation of Next
    pub(super) fn uses(&mut self, unnumbered: bool, key: i64, what: Use) {
        if unnumbered && !self.checking {
            match what {
                Use::Read => self.now.read.push(key),
                Use::Write { before } if self.now.wrote.iter().all(|(k, _)| *k != key) => {
                    self.now.wrote.push((key, before));
                }
                Use::Write { .. } => {}
            }
            return;
        }
        self.collided |= self.waiting.iter().chain([&self.now]).any(|later| {
            later.wrote.iter().any(|(k, _)| *k == key)
                || matches!(what, Use::Write { .. }) && later.read.contains(&key)
        });
    }

    /// Keeps `line` if a check ran ahead and printed it, else gives it back to print now
    pub(super) fn print(&mut self, unnumbered: bool, line: Line) -> Option<Line> {
        if unnumbered && !self.checking {
            self.now.lines.push(line);
            return None;
        }
        Some(line)
    }

    /// A successor was built: its checks wait for it
    pub(super) fn built(&mut self) {
        self.waiting.push_back(std::mem::take(&mut self.now));
    }

    /// Undoes the checks since the last successor, which belong to no successor the search takes
    pub(super) fn drop_last(&mut self, registers: &mut RegisterFile) {
        std::mem::take(&mut self.now).put_back(registers);
    }

    /// Undoes the checks of every successor the search will not check
    pub(super) fn drop_waiting(&mut self, registers: &mut RegisterFile) {
        for checks in self.waiting.drain(..).rev() {
            checks.put_back(registers);
        }
    }

    /// Says whether the search checks successors from now on, or generates them
    pub(super) fn set_checking(&mut self, checking: bool) {
        self.checking = checking;
    }

    /// The search checks the next successor: what its CONSTRAINT printed
    pub(super) fn check_next(&mut self) -> Vec<Line> {
        self.waiting.pop_front().unwrap_or_default().lines
    }

    /// Whether the checks of the last successor built did anything
    pub(super) fn last_checked(&self) -> bool {
        self.waiting.back().is_some_and(|c| !(c.lines.is_empty() && c.read.is_empty() && c.wrote.is_empty()))
    }

    /// What the checks of each successor the walk built printed, for a search that checks them
    /// as it likes
    pub(super) fn take_lines(&mut self) -> Vec<Vec<Line>> {
        self.waiting.drain(..).map(|checks| checks.lines).collect()
    }

    pub(super) fn collided(&self) -> bool {
        self.collided
    }
}
