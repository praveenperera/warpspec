//! What a compiled CPU runner's claim settled to once the reference machine verified it, and
//! the TLC answers the runner tests expect for the cut ring

use warpspec_interp::{Report, Verdict};

/// A verified answer: the verdict, TLC's generated, distinct and depth counts, and the values
/// of `x` or `y` along the trace TLC prints
#[derive(Debug, PartialEq)]
pub struct Settled {
    pub verdict: Verdict,
    pub counts: (u64, u64, u64),
    pub trace: Option<Vec<i64>>,
}

impl Settled {
    /// The answer a finished report gives
    pub fn of(report: &Report) -> Self {
        Self {
            verdict: report.verdict.clone(),
            counts: (
                report.stats.generated,
                report.stats.distinct,
                report.stats.depth,
            ),
            trace: xs(report),
        }
    }
}

/// The values of the integer variable `x` or `y` along the trace TLC prints, in order
fn xs(report: &Report) -> Option<Vec<i64>> {
    let trace = report.trace.as_ref()?;
    Some(
        trace
            .text
            .lines()
            .filter_map(|l| {
                let l = l.trim();
                let (var, value) = l.strip_prefix("/\\ ").unwrap_or(l).split_once(" = ")?;
                matches!(var, "x" | "y").then(|| value.trim().parse().unwrap())
            })
            .collect(),
    )
}

/// TLC exits 0 on the ring with 4 states generated, 3 distinct, to depth 3
pub fn ring_passes() -> Settled {
    Settled {
        verdict: Verdict::Passed,
        counts: (4, 3, 3),
        trace: None,
    }
}

/// TLC exits 12 with the promoted `P` violated at the kept `x = 2`: 3 generated, 3 distinct,
/// depth 3, trace 0, 1, 2
pub fn p_kept() -> Settled {
    Settled {
        verdict: Verdict::Violated {
            invariant: "P".into(),
        },
        counts: (3, 3, 3),
        trace: Some(vec![0, 1, 2]),
    }
}

/// TLC exits 12 with the promoted `P` violated at the pruned `x = 2`: 3 generated, 2 distinct,
/// depth 2, trace 0, 1 and the pruned 2
pub fn p_pruned() -> Settled {
    Settled {
        verdict: Verdict::Violated {
            invariant: "P".into(),
        },
        counts: (3, 2, 2),
        trace: Some(vec![0, 1, 2]),
    }
}
