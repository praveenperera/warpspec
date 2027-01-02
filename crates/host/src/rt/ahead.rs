//! What a compiled walk does before TLC would. A walk runs the CONSTRAINT of a successor, and the
//! invariants of one it prunes, as it builds it, in the order of a breadth-first search. Another
//! search takes them at another time ([`Taking`]), so their prints wait here until it does. Their
//! register writes cannot wait, as a later one may read them, so an operation that TLC makes first
//! and that shares a register with them has no right answer

use std::collections::VecDeque;

use warpspec_abi::CHECK_EFFECT;

use super::{Line, RegisterFile};

/// What makes an effect or a read, which the model says in its number
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum By {
    Next,
    Constraint,
    /// An invariant or a PROPERTY of a step
    Invariant,
}

impl By {
    pub(super) fn of(fx: u64) -> Self {
        match fx {
            0 => Self::Invariant,
            fx if fx & CHECK_EFFECT != 0 => Self::Constraint,
            _ => Self::Next,
        }
    }
}

/// When a search takes the checks a walk ran on a successor as it built it
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Taking {
    /// Once the action has built every successor, the constraints before the invariants: `-dfid`
    Later,
    /// Before the next successor, the invariants before the constraints: a random walk
    InvariantsFirst,
    /// The constraints alone: a state expanded again for a temporal check
    Constraints,
}

/// The checks a walk ran ahead of the operations TLC makes before them
pub(super) struct Ahead {
    taking: Taking,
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
    constraints: Done,
    invariants: Done,
}

#[derive(Default)]
struct Done {
    lines: Vec<Line>,
    read: Vec<i64>,
    /// The registers written, each beside its value before the first write
    wrote: Vec<(i64, Option<i64>)>,
}

/// One use of a register
#[derive(Clone, Copy)]
pub(super) enum Use {
    Read,
    Write { before: Option<i64> },
}

impl Done {
    fn uses(&mut self, key: i64, what: Use) {
        match what {
            Use::Read => self.read.push(key),
            Use::Write { before } if !self.writes(key) => self.wrote.push((key, before)),
            Use::Write { .. } => {}
        }
    }

    fn writes(&self, key: i64) -> bool {
        self.wrote.iter().any(|(k, _)| *k == key)
    }

    /// Whether `what`, a use of register `key`, shows which of the two came first
    fn shows(&self, key: i64, what: Use) -> bool {
        self.writes(key) || matches!(what, Use::Write { .. }) && self.read.contains(&key)
    }

    /// Whether a register shows which of the two came first
    fn shares(&self, other: &Self) -> bool {
        self.read.iter().any(|key| other.writes(*key))
            || self.wrote.iter().any(|(key, before)| other.shows(*key, Use::Write { before: *before }))
    }

    fn put_back(self, registers: &mut RegisterFile) {
        for (key, before) in self.wrote {
            match before {
                Some(value) => registers.insert(key, value),
                None => registers.remove(&key),
            };
        }
    }
}

impl Checks {
    fn parts(&self) -> [&Done; 2] {
        [&self.constraints, &self.invariants]
    }

    /// Undoes the checks, the last first
    fn put_back(self, registers: &mut RegisterFile) {
        self.invariants.put_back(registers);
        self.constraints.put_back(registers);
    }
}

impl Ahead {
    pub(super) fn new(taking: Taking) -> Self {
        Self { taking, checking: false, now: Checks::default(), waiting: VecDeque::new(), collided: false }
    }

    /// The checks of `by` that the walk runs ahead of the search, none for an operation the search
    /// makes now
    fn early(&mut self, by: By) -> Option<&mut Done> {
        match by {
            By::Constraint if !self.checking => Some(&mut self.now.constraints),
            By::Invariant if !self.checking => Some(&mut self.now.invariants),
            By::Next | By::Constraint | By::Invariant => None,
        }
    }

    /// Records the use of register `key`
    pub(super) fn uses(&mut self, by: By, key: i64, what: Use) {
        if let Some(done) = self.early(by) {
            done.uses(key, what);
            return;
        }
        self.collided |= self.waiting.iter().chain([&self.now]).flat_map(Checks::parts).any(|later| later.shows(key, what));
    }

    /// Keeps `line` if a check ran ahead and printed it, else gives it back to print now
    pub(super) fn print(&mut self, by: By, line: Line) -> Option<Line> {
        match self.early(by) {
            Some(done) => {
                done.lines.push(line);
                None
            }
            None => Some(line),
        }
    }

    /// A successor was built: its checks wait for it
    pub(super) fn built(&mut self, registers: &mut RegisterFile) {
        let mut checks = std::mem::take(&mut self.now);
        match self.taking {
            Taking::Later => {}
            Taking::InvariantsFirst => self.collided |= checks.constraints.shares(&checks.invariants),
            Taking::Constraints => std::mem::take(&mut checks.invariants).put_back(registers),
        }
        self.waiting.push_back(checks);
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

    /// The search checks the next successor: what its checks printed, in TLC's order
    pub(super) fn check_next(&mut self) -> Vec<Line> {
        let Checks { constraints, invariants } = self.waiting.pop_front().unwrap_or_default();
        let (mut first, then) = match self.taking {
            Taking::Later | Taking::Constraints => (constraints.lines, invariants.lines),
            Taking::InvariantsFirst => (invariants.lines, constraints.lines),
        };
        first.extend(then);
        first
    }

    /// The next successor fails an invariant before TLC asks its constraints, which are undone:
    /// what its invariants printed
    pub(super) fn fail_next(&mut self, registers: &mut RegisterFile) -> Vec<Line> {
        let Checks { constraints, invariants } = self.waiting.pop_front().unwrap_or_default();
        constraints.put_back(registers);
        invariants.lines
    }

    /// What the constraints of each successor the walk built printed, for a search that checks them
    /// as it likes
    pub(super) fn take_lines(&mut self) -> Vec<Vec<Line>> {
        self.waiting.drain(..).map(|checks| checks.constraints.lines).collect()
    }

    pub(super) fn collided(&self) -> bool {
        self.collided
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const SET: Use = Use::Write { before: None };

    fn line(text: &str) -> Line {
        vec![text.to_owned()]
    }

    #[test]
    fn a_number_says_what_makes_an_effect() {
        assert_eq!([0, 7, 7 | CHECK_EFFECT].map(By::of), [By::Invariant, By::Next, By::Constraint]);
    }

    #[test]
    fn each_search_takes_the_checks_in_its_order() {
        let lines = |taking| {
            let mut ahead = Ahead::new(taking);
            assert_eq!(ahead.print(By::Next, line("next")), Some(line("next")));
            assert_eq!(ahead.print(By::Constraint, line("con")), None);
            assert_eq!(ahead.print(By::Invariant, line("inv")), None);
            ahead.built(&mut RegisterFile::new());
            ahead.check_next()
        };
        assert_eq!(lines(Taking::Later), ["con", "inv"].map(line));
        assert_eq!(lines(Taking::InvariantsFirst), ["inv", "con"].map(line));
    }

    #[test]
    fn a_failed_invariant_undoes_only_its_constraints() {
        let mut registers = RegisterFile::from([(1, 10), (2, 20)]);
        let mut ahead = Ahead::new(Taking::InvariantsFirst);
        ahead.uses(By::Constraint, 1, Use::Write { before: None });
        ahead.print(By::Constraint, line("con"));
        ahead.uses(By::Invariant, 2, Use::Write { before: Some(5) });
        ahead.print(By::Invariant, line("inv"));
        ahead.built(&mut registers);
        assert_eq!(ahead.fail_next(&mut registers), [line("inv")]);
        assert_eq!(registers, RegisterFile::from([(2, 20)]));
        assert!(!ahead.collided());
    }

    #[test]
    fn checks_that_share_a_register_collide_only_where_their_order_changes() {
        let collided = |taking, constraint, invariant| {
            let mut ahead = Ahead::new(taking);
            ahead.uses(By::Constraint, 1, constraint);
            ahead.uses(By::Invariant, 1, invariant);
            ahead.built(&mut RegisterFile::new());
            ahead.collided()
        };
        for (constraint, invariant, shares) in [(SET, Use::Read, true), (Use::Read, SET, true), (SET, SET, true), (Use::Read, Use::Read, false)] {
            assert_eq!(collided(Taking::InvariantsFirst, constraint, invariant), shares);
            assert!(!collided(Taking::Later, constraint, invariant));
        }
    }

    #[test]
    fn an_operation_collides_with_a_check_tlc_makes_after_it() {
        let collided = |what| {
            let mut ahead = Ahead::new(Taking::Later);
            ahead.uses(By::Constraint, 1, SET);
            ahead.built(&mut RegisterFile::new());
            ahead.uses(By::Next, 1, what);
            ahead.collided()
        };
        assert!(collided(Use::Read) && collided(SET));
    }
}
