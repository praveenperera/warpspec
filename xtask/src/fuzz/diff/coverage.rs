//! How attempted comparisons end, and the coverage a campaign must reach before its
//! agreement counts
//!
//! `fuzz diff` (one comparison per spec and check) and the stock FuzzTLA matrix (one per
//! TLC-valid entry) both record each comparison as exactly one [`Terminal`] in a [`Tally`].
//! Every total is derived from those counts, so `compared == matched + mismatched` holds by
//! construction and a refusal or a timeout can never pass for a comparison

use std::fmt;

use serde::de::Error as _;
use serde::{Deserialize, Deserializer, Serialize, Serializer};

/// Measured worker participation on matching runs, excluding unmeasured startup results
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize)]
pub struct WorkerCoverage {
    pub measured_runs: u64,
    pub max_workers_ran: Option<u32>,
    pub parallel_batches: u64,
    pub parallel_runs: u64,
}

impl WorkerCoverage {
    pub(super) fn record(&mut self, workers: u32, batches: u64) {
        self.measured_runs = self.measured_runs.saturating_add(1);
        self.max_workers_ran = self.max_workers_ran.max(Some(workers));
        self.parallel_batches = self.parallel_batches.saturating_add(batches);
        self.parallel_runs = self
            .parallel_runs
            .saturating_add(u64::from(workers >= 2 && batches > 0));
    }
}

/// How one comparison ended
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Terminal {
    /// Both sides answered and everything compared matched
    Matched,
    /// Both sides answered and something differed, or warpspec faulted: a candidate bug
    Mismatched,
    /// warpspec stopped without a verdict, such as on an encoding limit or uncertain replay
    Refused,
    /// The requested backend or mode cannot run this model
    Unsupported,
    /// A side ran past its time limit
    TimedOut,
    /// The reference gave no verdict to compare with (TLC rejected the spec or crashed)
    NoReference,
    /// Not run by design: the template skips the mode, or warpspec never saw the entry
    Skipped,
}

impl Terminal {
    pub fn label(self) -> &'static str {
        match self {
            Terminal::Matched => "matched",
            Terminal::Mismatched => "mismatched",
            Terminal::Refused => "refused",
            Terminal::Unsupported => "unsupported",
            Terminal::TimedOut => "timed_out",
            Terminal::NoReference => "no_reference",
            Terminal::Skipped => "skipped",
        }
    }

    /// Whether both sides answered, so the comparison counts toward coverage
    pub fn compared(self) -> bool {
        matches!(self, Terminal::Matched | Terminal::Mismatched)
    }
}

/// The comparisons of one mode, shard or campaign, by how they ended
///
/// Only the per-outcome counts are stored; `attempted` and `compared` are derived, and a
/// serialized tally whose derived fields disagree with its counts is refused on parse
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Tally {
    matched: u64,
    mismatched: u64,
    refused: u64,
    unsupported: u64,
    timed_out: u64,
    no_reference: u64,
    skipped: u64,
}

impl Tally {
    /// Records one comparison's outcome
    pub fn record(&mut self, t: Terminal) {
        let slot = match t {
            Terminal::Matched => &mut self.matched,
            Terminal::Mismatched => &mut self.mismatched,
            Terminal::Refused => &mut self.refused,
            Terminal::Unsupported => &mut self.unsupported,
            Terminal::TimedOut => &mut self.timed_out,
            Terminal::NoReference => &mut self.no_reference,
            Terminal::Skipped => &mut self.skipped,
        };
        *slot = slot.saturating_add(1);
    }

    /// Adds another tally's counts
    pub fn merge(&mut self, other: &Tally) {
        self.matched = self.matched.saturating_add(other.matched);
        self.mismatched = self.mismatched.saturating_add(other.mismatched);
        self.refused = self.refused.saturating_add(other.refused);
        self.unsupported = self.unsupported.saturating_add(other.unsupported);
        self.timed_out = self.timed_out.saturating_add(other.timed_out);
        self.no_reference = self.no_reference.saturating_add(other.no_reference);
        self.skipped = self.skipped.saturating_add(other.skipped);
    }

    pub fn count(&self, t: Terminal) -> u64 {
        match t {
            Terminal::Matched => self.matched,
            Terminal::Mismatched => self.mismatched,
            Terminal::Refused => self.refused,
            Terminal::Unsupported => self.unsupported,
            Terminal::TimedOut => self.timed_out,
            Terminal::NoReference => self.no_reference,
            Terminal::Skipped => self.skipped,
        }
    }

    pub fn matched(&self) -> u64 {
        self.matched
    }

    pub fn mismatched(&self) -> u64 {
        self.mismatched
    }

    pub fn refused(&self) -> u64 {
        self.refused
    }

    pub fn timed_out(&self) -> u64 {
        self.timed_out
    }

    pub fn no_reference(&self) -> u64 {
        self.no_reference
    }

    pub fn skipped(&self) -> u64 {
        self.skipped
    }

    /// Comparisons where both sides answered: `matched + mismatched`
    pub fn compared(&self) -> u64 {
        self.matched.saturating_add(self.mismatched)
    }

    /// Comparisons that ran: everything but the skipped ones
    pub fn attempted(&self) -> u64 {
        self.compared()
            .saturating_add(self.refused)
            .saturating_add(self.unsupported)
            .saturating_add(self.timed_out)
            .saturating_add(self.no_reference)
    }

    /// The share of attempted comparisons that compared, in percent, or `None` when none ran
    pub fn coverage_pct(&self) -> Option<f64> {
        let attempted = self.attempted();
        (attempted > 0).then(|| self.compared() as f64 * 100.0 / attempted as f64)
    }
}

impl FromIterator<Terminal> for Tally {
    fn from_iter<I: IntoIterator<Item = Terminal>>(iter: I) -> Self {
        let mut t = Tally::default();
        for x in iter {
            t.record(x);
        }
        t
    }
}

/// A tally as written to JSON: the stored counts with the derived totals beside them
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct TallyOut {
    attempted: u64,
    compared: u64,
    matched: u64,
    mismatched: u64,
    refused: u64,
    unsupported: u64,
    timed_out: u64,
    no_reference: u64,
    skipped: u64,
}

impl Serialize for Tally {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        TallyOut {
            attempted: self.attempted(),
            compared: self.compared(),
            matched: self.matched,
            mismatched: self.mismatched,
            refused: self.refused,
            unsupported: self.unsupported,
            timed_out: self.timed_out,
            no_reference: self.no_reference,
            skipped: self.skipped,
        }
        .serialize(s)
    }
}

impl<'de> Deserialize<'de> for Tally {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        let j = TallyOut::deserialize(d)?;
        let t = Tally {
            matched: j.matched,
            mismatched: j.mismatched,
            refused: j.refused,
            unsupported: j.unsupported,
            timed_out: j.timed_out,
            no_reference: j.no_reference,
            skipped: j.skipped,
        };
        let c = j.compared;
        if c != t.compared() {
            return Err(D::Error::custom(format!(
                "compared {c} is not matched {} + mismatched {}",
                t.matched, t.mismatched
            )));
        }
        let a = j.attempted;
        if a != t.attempted() {
            return Err(D::Error::custom(format!(
                "attempted {a} is not the {} the outcome counts sum to",
                t.attempted()
            )));
        }
        Ok(t)
    }
}

/// What a mandatory mode, or a matrix run, must compare before its agreement counts
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Threshold {
    /// The fewest comparisons; zero comparisons always fail
    pub min_compared: u64,
    /// The smallest share of attempted comparisons that compared, in percent
    pub min_coverage_pct: u8,
}

/// Why a tally falls short of its [`Threshold`]
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Shortfall {
    /// Nothing compared, whatever ran
    NoComparisons {
        attempted: u64,
    },
    /// Only wide searches compared in a mixed campaign
    NoOriginalComparisons {
        attempted: u64,
    },
    /// Wide searches ran but no matching run shared work
    NoParallelDispatch {
        wide_attempts: u64,
    },
    TooFewComparisons {
        compared: u64,
        min: u64,
    },
    LowCoverage {
        compared: u64,
        attempted: u64,
        min_pct: u8,
    },
}

impl fmt::Display for Shortfall {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Shortfall::NoComparisons { attempted } => {
                write!(f, "0 comparisons of {attempted} attempted")
            }
            Shortfall::NoOriginalComparisons { attempted } => {
                write!(
                    f,
                    "0 comparisons of {attempted} original cases; only wide searches compared"
                )
            }
            Shortfall::NoParallelDispatch { wide_attempts } => write!(
                f,
                "{wide_attempts} wide searches attempted, no matching run reported workers_ran >= 2 and parallel_batches > 0"
            ),
            Shortfall::TooFewComparisons { compared, min } => {
                write!(f, "{compared} comparisons, fewer than the minimum {min}")
            }
            Shortfall::LowCoverage {
                compared,
                attempted,
                min_pct,
            } => write!(
                f,
                "{compared} of {attempted} attempted compared, under the minimum {min_pct}%"
            ),
        }
    }
}

impl Threshold {
    /// Why `t` falls short, or `None` when it meets the threshold
    pub fn shortfall(&self, t: &Tally) -> Option<Shortfall> {
        let (compared, attempted) = (t.compared(), t.attempted());
        if compared == 0 {
            return Some(Shortfall::NoComparisons { attempted });
        }
        if compared < self.min_compared {
            return Some(Shortfall::TooFewComparisons {
                compared,
                min: self.min_compared,
            });
        }
        // integer arithmetic in u128, so no product wraps and no rounding passes a share
        // just under the line
        if u128::from(compared) * 100 < u128::from(self.min_coverage_pct) * u128::from(attempted) {
            return Some(Shortfall::LowCoverage {
                compared,
                attempted,
                min_pct: self.min_coverage_pct,
            });
        }
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sharing_requires_workers_and_batches_in_the_same_run() {
        let mut coverage = WorkerCoverage::default();
        coverage.record(1, 2);
        coverage.record(4, 0);
        assert_eq!(coverage.parallel_runs, 0);
        coverage.record(2, 1);
        assert_eq!(coverage.parallel_runs, 1);
    }

    const ALL: [Terminal; 7] = [
        Terminal::Matched,
        Terminal::Mismatched,
        Terminal::Refused,
        Terminal::TimedOut,
        Terminal::NoReference,
        Terminal::Skipped,
        Terminal::Unsupported,
    ];

    #[test]
    fn totals_derive_from_outcomes_and_round_trip() {
        let t: Tally = ALL
            .iter()
            .enumerate()
            .flat_map(|(i, &x)| std::iter::repeat_n(x, i + 1))
            .collect();
        assert_eq!(t.matched(), 1);
        assert_eq!(t.mismatched(), 2);
        assert_eq!(t.compared(), 3);
        assert_eq!(t.compared(), t.matched() + t.mismatched());
        assert_eq!(t.attempted(), 1 + 2 + 3 + 4 + 5 + 7);
        assert_eq!(t.skipped(), 6);
        let summed: u64 = ALL.iter().map(|&x| t.count(x)).sum();
        assert_eq!(summed, t.attempted() + t.skipped());

        let v = serde_json::to_value(t).unwrap();
        assert_eq!(v["compared"], 3);
        assert_eq!(v["attempted"], 22);
        assert_eq!(v["timed_out"], 4);
        let back: Tally = serde_json::from_value(v).unwrap();
        assert_eq!(back, t);
    }

    #[test]
    fn a_tally_whose_totals_disagree_with_its_counts_is_refused() {
        let mut forged = serde_json::to_value(Tally::default()).unwrap();
        forged["compared"] = 40.into();
        let err = serde_json::from_value::<Tally>(forged).unwrap_err();
        assert!(err.to_string().contains("compared 40"), "{err}");
        let forged = serde_json::json!({"attempted": 1, "matched": 2});
        assert!(serde_json::from_value::<Tally>(forged).is_err());
    }

    #[test]
    fn refusals_and_timeouts_never_meet_a_threshold() {
        let th = Threshold {
            min_compared: 1,
            min_coverage_pct: 0,
        };
        let refused: Tally = std::iter::repeat_n(Terminal::Refused, 40).collect();
        let timed_out: Tally = std::iter::repeat_n(Terminal::TimedOut, 40).collect();
        let skipped: Tally = std::iter::repeat_n(Terminal::Skipped, 40).collect();
        for t in [refused, timed_out, skipped, Tally::default()] {
            assert_eq!(t.compared(), 0);
            assert!(
                matches!(th.shortfall(&t), Some(Shortfall::NoComparisons { .. })),
                "{t:?}"
            );
        }
        assert_eq!(
            th.shortfall(&refused),
            Some(Shortfall::NoComparisons { attempted: 40 })
        );
    }

    #[test]
    fn coverage_and_minimum_count_are_enforced_exactly() {
        let th = Threshold {
            min_compared: 3,
            min_coverage_pct: 50,
        };
        let mut t: Tally = std::iter::repeat_n(Terminal::Matched, 2).collect();
        assert_eq!(
            th.shortfall(&t),
            Some(Shortfall::TooFewComparisons {
                compared: 2,
                min: 3
            })
        );
        t.record(Terminal::Mismatched);
        assert_eq!(th.shortfall(&t), None);
        // 3 of 6 is exactly 50%, 3 of 7 is under it
        for _ in 0..3 {
            t.record(Terminal::Refused);
        }
        assert_eq!(th.shortfall(&t), None);
        t.record(Terminal::TimedOut);
        assert_eq!(
            th.shortfall(&t),
            Some(Shortfall::LowCoverage {
                compared: 3,
                attempted: 7,
                min_pct: 50
            })
        );
        // skipped comparisons are no attempts and lower no share
        let mut s = t;
        s.record(Terminal::Skipped);
        assert_eq!(s.attempted(), t.attempted());
    }
}
