//! How far the workers run ahead of a search whose rows print or write registers
//!
//! A worker finds out that a row has an effect by trying it, and the row is then walked in
//! order, so what the workers made of the rows after it is thrown away. The more often that
//! happens, the fewer rows they are asked for, down to none for a while

use std::ops::Range;

/// The fewest rows worth asking the workers for once effects were met
const FEW: usize = 64;
/// The most rows walked in order before the workers are asked again
const MOST_ALONE: usize = 4096;

pub(super) struct Pace {
    /// Rows to walk in order before the workers are asked again
    alone: usize,
    /// How many that is the next time a row that follows an effect has one too
    wait: usize,
    /// The most rows to ask the workers for
    reach: usize,
    /// Rows they settled since the last effect
    clean: usize,
}

impl Default for Pace {
    fn default() -> Self {
        Self { alone: 0, wait: 1, reach: usize::MAX, clean: 0 }
    }
}

impl Pace {
    /// Whether the workers settle the next rows
    pub(super) fn together(&self) -> bool {
        self.alone == 0
    }

    /// The part of `rows` to ask them for
    pub(super) fn reach(&self, rows: Range<usize>) -> Range<usize> {
        rows.start..rows.end.min(rows.start.saturating_add(self.reach))
    }

    /// They settled `rows` rows
    pub(super) fn settled(&mut self, rows: usize) {
        self.clean = self.clean.saturating_add(rows);
        if self.clean >= self.reach {
            self.reach = self.reach.saturating_mul(2);
        }
    }

    /// One row was walked in order, which had effects or not
    pub(super) fn walked(&mut self, effects: bool) {
        self.alone = self.alone.saturating_sub(1);
        if !effects {
            self.clean = self.clean.saturating_add(1);
            return;
        }
        self.reach = self.clean.saturating_mul(2).max(FEW);
        if self.alone == 0 {
            self.wait = if self.clean > self.wait { 1 } else { (self.wait * 2).min(MOST_ALONE) };
            self.alone = self.wait;
        }
        self.clean = 0;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rows_that_all_have_effects_soon_leave_the_workers_alone() {
        let mut pace = Pace::default();
        let asked = (0..100_000)
            .filter(|_| {
                let asked = pace.together();
                if asked {
                    pace.settled(0);
                }
                pace.walked(true);
                asked
            })
            .count();
        assert!(asked < 40, "{asked}");
    }

    #[test]
    fn a_rare_effect_shortens_the_reach_to_the_gap_between_effects() {
        let mut pace = Pace::default();
        assert_eq!(pace.reach(0..1_000_000), 0..1_000_000);
        pace.settled(1000);
        pace.walked(true);
        pace.walked(false);
        assert!(pace.together());
        assert_eq!(pace.reach(1002..1_000_000), 1002..3002);
        pace.settled(2000);
        assert_eq!(pace.reach(3002..1_000_000), 3002..7002);
    }
}
