//! When the liveness checks search the state graph for a violation, which the CLI, the
//! runner's liveness pass and the tier-0 interpreter must agree on
//!
//! TLC's `-lncheck final` (and `seqfinal`) checks liveness once, on the complete state graph.
//! Its default strategy also checks the graph as it grows: workers pause between two states
//! and the checks run over the states expanded so far, skipping every state whose successors
//! are not yet known (`LiveWorker.checkSccs`), so a cycle found there is one of the complete
//! graph too. TLC pauses on a timer, which no other run repeats; warpspec pauses where a
//! breadth-first level ends, once the distinct states reach a checkpoint of
//! [`Checkpoints::FIRST`] times a power of [`Checkpoints::GROWTH`], a place a one-worker TLC
//! search can pause at too, so a violation found there is the one TLC reports when its timer
//! fires there, with its counts and counterexample

/// When a breadth-first search runs its liveness checks
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum LivenessCheck {
    /// Once, on the complete state graph: TLC's `-lncheck final`
    #[default]
    Final,
    /// At each [`Checkpoints`] level boundary over the states expanded so far, then on the
    /// complete graph: TLC's default `-lncheck` strategy, paced by states rather than time
    Periodic,
}

impl LivenessCheck {
    /// The name the runner's `--liveness-check` takes
    pub const fn as_wire(self) -> &'static str {
        match self {
            Self::Final => "final",
            Self::Periodic => "periodic",
        }
    }
}

/// The distinct-state counts at which a [`LivenessCheck::Periodic`] search checks the graph
/// expanded so far
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Checkpoints {
    next: u64,
}

impl Default for Checkpoints {
    fn default() -> Self {
        Self::new()
    }
}

impl Checkpoints {
    /// The distinct states the first check waits for
    pub const FIRST: u64 = 1 << 16;
    /// How much the checkpoints grow by, so a search makes a check for each fourfold growth
    /// of its graph at most
    pub const GROWTH: u64 = 4;

    /// The schedule from its first checkpoint
    pub const fn new() -> Self {
        Self { next: Self::FIRST }
    }

    /// The distinct states the next check waits for
    pub const fn next(&self) -> u64 {
        self.next
    }

    /// Whether a level boundary with `distinct` states found is a checkpoint, moving the
    /// schedule past `distinct` when it is. A search whose level found no new state is
    /// complete, and its final check is the one that runs, so the caller asks only while
    /// states are left to expand
    pub fn due(&mut self, distinct: u64) -> bool {
        if distinct < self.next {
            return false;
        }
        // saturates at u64::MAX, past which no count reaches
        while self.next <= distinct && self.next != u64::MAX {
            self.next = self.next.saturating_mul(Self::GROWTH);
        }
        true
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn checkpoints_grow_by_four_from_65536_and_skip_counts_a_level_jumps_past() {
        let mut c = Checkpoints::new();
        assert!(!c.due(0));
        assert!(!c.due(65_535));
        assert!(c.due(65_536));
        assert_eq!(c.next(), 262_144);
        assert!(!c.due(262_143));
        // one wide level past two checkpoints checks once, then waits for the one after
        assert!(c.due(1_048_576 + 5));
        assert_eq!(c.next(), 4_194_304);
        assert!(c.due(u64::MAX));
        assert_eq!(c.next(), u64::MAX);
        assert!(c.due(u64::MAX));
    }

    #[test]
    fn wire_names_are_the_runner_flag_values() {
        assert_eq!(LivenessCheck::Final.as_wire(), "final");
        assert_eq!(LivenessCheck::Periodic.as_wire(), "periodic");
        assert_eq!(LivenessCheck::default(), LivenessCheck::Final);
    }
}
