//! Shared compact-set breadth-first search orchestration (`--compact` without `--spill`).
//!
//! Two execution layouts share this module:
//! - [`run_device_compact`]: device-resident frontiers (`cur`, `cand`, `next` stay in discrete
//!   GPU memory — used by CUDA `--compact`).
//! - [`run_host_compact`]: host-chunked frontiers over a [`crate::spill::SpillDevice`] (used by
//!   Metal `--compact` on unified memory, where fixed GPU buffers expand arbitrary frontier widths).

mod device;
mod host;

use eyre::Result;
use serde_json::{Value, json};
use warpspec_store::cset;

use crate::error::SearchError;
pub use device::{
    CompactDevice, DeviceCompactConfig, DeviceCompactOutcome, SetStats, run_device_compact,
};
pub use host::{HostCompactOutcome, run_host_compact};

/// Validates `--compact` bucket bounds before starting a compact or spill search.
pub fn validate_buckets(nb: u64) -> Result<(), SearchError> {
    if !(cset::MIN_NB..=1 << 32).contains(&nb) {
        return Err(SearchError::Stopped(format!(
            "--compact takes {}..=2^32 buckets",
            cset::MIN_NB
        )));
    }
    Ok(())
}

/// Formats a compact-set report object for JSON summaries.
pub fn compact_report(g: cset::Geo, distinct: Option<u64>) -> Value {
    let mut obj = json!({
        "buckets": g.nb,
        "entry_bits": g.wbits,
        "per_bucket": g.per,
        "bytes": g.bytes(),
    });
    if let Some(d) = distinct {
        obj["bytes_per_state"] = json!(g.bytes() as f64 / d.max(1) as f64);
        obj["load"] = json!(d as f64 / (g.nb * g.per as u64) as f64);
    }
    obj
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::abi::ERR_SET_FULL;
    use crate::abi::{ERR_FRONTIER_FULL, ERR_INVARIANT};
    use crate::compact::host::MemFrontier;

    #[test]
    fn frontier_rejects_a_wrapped_word_count() {
        assert!(MemFrontier::new(2, usize::MAX / 2 + 1).is_err());
        assert_eq!(MemFrontier::new(2, 8).unwrap().chunk_words, 16);
    }

    fn config(frontier: u64, cands: u64) -> DeviceCompactConfig {
        DeviceCompactConfig {
            slots: 64,
            frontier,
            cands,
            buckets: 16,
            levels: false,
            progress: None,
        }
    }

    #[test]
    fn a_candidate_count_past_its_buffer_or_a_device_word_is_a_full_frontier() {
        let word = u64::from(u32::MAX);
        let small = config(8, 8);
        let wide = config(8, 1 << 40);
        for symmetry in [false, true] {
            assert_eq!(small.candidate_errors(symmetry, 0, 8), 0);
            // the low word of each count would fit, so a wrapped one would pass
            for needed in [9, word + 1, word + 9, u64::MAX] {
                assert_eq!(
                    small.candidate_errors(symmetry, 0, needed),
                    ERR_FRONTIER_FULL,
                    "{symmetry} {needed}"
                );
            }
        }
        // a winner's index is one device word, so only an orbit search stops there
        assert_eq!(wide.candidate_errors(true, 0, word), 0);
        assert_eq!(wide.candidate_errors(true, 0, word + 1), ERR_FRONTIER_FULL);
        assert_eq!(wide.candidate_errors(false, 0, word + 1), 0);
        assert_eq!(
            wide.level_errors(0, 0, word + 1, false),
            ERR_FRONTIER_FULL,
            "the next frontier's count is not truncated either"
        );
    }

    #[test]
    fn incomplete_orbits_keep_all_capacity_flags() {
        let cfg = config(8, 8);
        let full = cfg.candidate_errors(true, 0, 9);
        assert_eq!(
            cfg.level_errors(full, ERR_SET_FULL | ERR_INVARIANT, 0, true),
            ERR_SET_FULL | ERR_FRONTIER_FULL
        );
    }
}

#[cfg(kani)]
mod proofs {
    use super::*;
    use crate::abi::ERR_SET_FULL;
    use crate::abi::{ERR_FRONTIER_FULL, ERR_TABLE_FULL};
    use crate::compact::host::chunk_capacity;
    use warpspec_store::spill::{Counts, grow_span};

    #[kani::proof]
    fn candidates() {
        let cfg = DeviceCompactConfig {
            slots: 0,
            frontier: kani::any(),
            cands: kani::any(),
            buckets: cset::MIN_NB,
            levels: false,
            progress: None,
        };
        let symmetry: bool = kani::any();
        let err: u64 = kani::any();
        let needed: u64 = kani::any();
        let full = cfg.candidate_errors(symmetry, err, needed);
        let missing = needed > cfg.cands || (symmetry && needed > u64::from(u32::MAX));
        assert!(full & ERR_TABLE_FULL == err & ERR_TABLE_FULL);
        assert!((full & ERR_FRONTIER_FULL != 0) == (missing || err & ERR_FRONTIER_FULL != 0));
        let next: u64 = kani::any();
        let reported = err | kani::any::<u64>();
        let level = cfg.level_errors(full, reported, next, symmetry && full != 0);
        let capacity = ERR_TABLE_FULL | ERR_FRONTIER_FULL | ERR_SET_FULL;
        let extra = if missing || next > cfg.frontier {
            ERR_FRONTIER_FULL
        } else {
            0
        };
        assert!(level & capacity == (reported & capacity) | extra);
        kani::cover!(symmetry && missing && reported == ERR_SET_FULL);
        kani::cover!(symmetry && needed > u64::from(u32::MAX) && needed <= cfg.cands && err == 0);
        kani::cover!(!symmetry && full == 0 && needed == u64::MAX);
        kani::cover!(needed > cfg.cands && err == ERR_TABLE_FULL);
    }

    #[kani::proof]
    fn generated() {
        let mut a = Counts {
            gen_all: kani::any(),
            gen_in: kani::any(),
            ..Counts::default()
        };
        let b = Counts {
            gen_all: kani::any(),
            gen_in: kani::any(),
            ..Counts::default()
        };
        let all = u128::from(a.gen_all) + u128::from(b.gen_all);
        let inside = u128::from(a.gen_in) + u128::from(b.gen_in);
        a.add_generated(b);
        let max = u128::from(u64::MAX);
        assert!(u128::from(a.gen_all) == all.min(max));
        assert!(u128::from(a.gen_in) == inside.min(max));
        kani::cover!(all > max && inside < max);
        kani::cover!(inside > max && all > max);
    }

    #[kani::proof]
    fn expansion_growth() {
        let span: usize = kani::any();
        let chunk: usize = kani::any();
        let streak: u32 = kani::any();
        kani::assume(0 < span && span <= chunk);
        let (width, n) = grow_span(span, chunk, streak);
        assert!(span <= width && width <= chunk);
        if streak >= 15 && span < chunk {
            assert!(width as u128 == (2 * span as u128).min(chunk as u128) && n == 0);
        } else {
            assert!(
                width == span && u64::from(n) == (u64::from(streak) + 1).min(u64::from(u32::MAX))
            );
        }
        kani::cover!(streak == u32::MAX && n == u32::MAX);
        kani::cover!(width > span && width == chunk);
    }

    #[kani::proof]
    fn frontier_growth() {
        let current: usize = kani::any();
        let need: usize = kani::any();
        let limit: usize = kani::any();
        kani::assume(current < need && need <= limit);
        let cap = chunk_capacity(need, current, limit);
        assert!(need <= cap && cap <= limit);
        kani::cover!(current > usize::MAX / 2);
        kani::cover!(cap == limit && need < limit);
    }
}
