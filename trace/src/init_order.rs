//! The order TLC checks Init's states in, which every backend that checks them as a batch
//! must stop by
//!
//! TLC checks each initial state as Init finds it, kept or pruned by the CONSTRAINT, and stops
//! on the first that fails. A state whose fingerprint an earlier one already has (under a
//! SYMMETRY or VIEW) is not checked at all. A batch, checked in parallel or on a GPU, ranks
//! its failures by invariant code instead, so a search that checks Init as a batch stops on
//! [`first_init_failure`] whenever Init fails

use std::fmt;

/// Where each of Init's pruned states that fails a check falls among Init's kept states
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PrunedPlaces<'a> {
    /// For each, by index into the model's `init_pruned`, how many of Init's kept states (before
    /// fingerprints are compared) Init lists before it
    Known(&'a [u32]),
    /// The model cannot say, as a model library's table cannot
    Unknown,
}

impl PrunedPlaces<'_> {
    /// Whether the pruned state at index `j` comes before the kept state at index `index` of
    /// Init's states; None when the model cannot say
    fn before(self, j: usize, index: usize) -> Option<bool> {
        match self {
            Self::Known(at) => Some(at.get(j).is_some_and(|&a| a as usize <= index)),
            Self::Unknown => None,
        }
    }
}

/// The first of Init's states to fail a check, in Init's order
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InitFailure {
    /// The kept initial state at this index of Init's states, failing with this code
    Kept { index: usize, code: u32 },
    /// The pruned initial state at this index of the model's `init_pruned`, failing with this
    /// code
    Pruned { j: usize, code: u32 },
}

impl InitFailure {
    /// The code of the check that fails
    pub fn code(self) -> u32 {
        match self {
            Self::Kept { code, .. } | Self::Pruned { code, .. } => code,
        }
    }
}

/// Both a kept and a pruned initial state fail, and the model cannot say which Init lists first
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Unordered;

impl fmt::Display for Unordered {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("an initial state the CONSTRAINT keeps and one it prunes both fail an invariant, and the model does not say which Init lists first, where TLC stops on that one; regenerate the model with this warpspec's generator")
    }
}

impl std::error::Error for Unordered {}

/// The first of Init's states to fail, in Init's order, as TLC stops on it. `kept` yields, in
/// Init's order, the index into Init's states and the code (0 when it holds) of each kept state
/// the search admits, the first of its fingerprint, and is read only up to its first failure.
/// `pruned` holds the code of each of the model's `init_pruned` (0 for a check this search
/// does not stop on), and `places` where each falls among the kept states
pub fn first_init_failure(
    kept: impl IntoIterator<Item = (usize, u32)>,
    pruned: &[u32],
    places: PrunedPlaces<'_>,
) -> Result<Option<InitFailure>, Unordered> {
    let first_pruned = pruned.iter().position(|&c| c != 0);
    let first_kept = kept.into_iter().find(|&(_, c)| c != 0);
    Ok(match (first_kept, first_pruned) {
        (None, None) => None,
        (None, Some(j)) => Some(InitFailure::Pruned { j, code: pruned[j] }),
        (Some((index, code)), None) => Some(InitFailure::Kept { index, code }),
        (Some((index, code)), Some(_)) => {
            let mut earlier = None;
            for (j, &c) in pruned.iter().enumerate().filter(|&(_, &c)| c != 0) {
                if places.before(j, index).ok_or(Unordered)? {
                    earlier = Some(InitFailure::Pruned { j, code: c });
                    break;
                }
            }
            Some(earlier.unwrap_or(InitFailure::Kept { index, code }))
        }
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A pruned state Init lists before the first failing kept state stops the run, whatever
    /// the codes; one listed after it does not
    #[test]
    fn the_first_failure_in_inits_order_stands() {
        // kept states 0, 1, 2; 0 fails with code 2, a pruned state after 2 fails with code 1
        let kept = [(0, 2), (1, 0), (2, 0)];
        assert_eq!(
            first_init_failure(kept, &[1], PrunedPlaces::Known(&[3])),
            Ok(Some(InitFailure::Kept { index: 0, code: 2 }))
        );
        // a pruned state before kept state 0
        assert_eq!(
            first_init_failure(kept, &[0, 3], PrunedPlaces::Known(&[0, 0])),
            Ok(Some(InitFailure::Pruned { j: 1, code: 3 }))
        );
        // only pruned states fail
        assert_eq!(
            first_init_failure([(0, 0)], &[0, 5], PrunedPlaces::Unknown),
            Ok(Some(InitFailure::Pruned { j: 1, code: 5 }))
        );
        // both fail, and the model cannot place the pruned one
        assert_eq!(
            first_init_failure(kept, &[1], PrunedPlaces::Unknown),
            Err(Unordered)
        );
        assert_eq!(
            first_init_failure([(0, 0), (4, 0)], &[0], PrunedPlaces::Known(&[1])),
            Ok(None)
        );
    }

    /// The kept states past the first failure are never read
    #[test]
    fn kept_states_are_read_only_to_the_first_failure() {
        let mut read = 0;
        let kept = (0..10).map(|i| {
            read += 1;
            (i, u32::from(i == 3))
        });
        let f = first_init_failure(kept, &[], PrunedPlaces::Known(&[]));
        assert_eq!(f, Ok(Some(InitFailure::Kept { index: 3, code: 1 })));
        assert_eq!(read, 4);
    }
}
