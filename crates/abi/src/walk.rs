//! SplitMix64 streams shared by the interpreter and compiled walks

fn mix(z: u64) -> u64 {
    let z = (z ^ (z >> 30)).wrapping_mul(MIX_1);
    let z = (z ^ (z >> 27)).wrapping_mul(MIX_2);
    z ^ (z >> 31)
}

/// SplitMix64's increment, which every device's generator also steps by
pub const GAMMA: u64 = 0x9E37_79B9_7F4A_7C15;

/// SplitMix64's first multiplier
pub const MIX_1: u64 = 0xBF58_476D_1CE4_E5B9;

/// SplitMix64's second multiplier
pub const MIX_2: u64 = 0x94D0_49BB_1331_11EB;

/// What separates the retries' seed from the kept-state stream's
pub const RETRY_SEED: u64 = 0xA5A5_5A5A_5A5A_5A5A;

/// Most top-level actions a device's step holds a visiting order for
pub const MAX_DEVICE_ACTIONS: u32 = 256;

/// Most pruned successors a device's step can draw retries from once one of them fails a check
pub const MAX_DEVICE_RETRIES: u32 = 64;

/// How a walk's step chooses among a state's successors
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum StepRule {
    /// `--simulate`: visit the top-level actions in a random order and move along the first
    /// one that keeps a successor
    Action {
        /// Top-level TLC actions of Next
        actions: u32,
    },
    /// `--generate`: try one random successor at a time until one is kept
    Successor,
}

/// Why a device's kernels cannot take steps by a [`StepRule`]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StepRuleError {
    /// The visiting order does not fit the kernels' tables
    Actions(u32),
    /// A slot maps to no action the rule visits
    Slot(u32),
}

impl core::fmt::Display for StepRuleError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Actions(n) => write!(
                f,
                "a GPU walk visits 1 to {MAX_DEVICE_ACTIONS} top-level actions, not {n}"
            ),
            Self::Slot(k) => write!(f, "slot {k} maps to no top-level action of the walk"),
        }
    }
}

impl StepRule {
    /// Whether a device can take this rule's steps over slots of the TLC actions `slots`, the
    /// one check every kernel emitter and runner makes
    pub fn device_check(self, slots: &[u32]) -> Result<(), StepRuleError> {
        let limit = match self {
            Self::Action { actions } => {
                if !(1..=MAX_DEVICE_ACTIONS).contains(&actions) {
                    return Err(StepRuleError::Actions(actions));
                }
                actions
            }
            Self::Successor => crate::NO_SLOT,
        };
        match slots.iter().position(|&a| a >= limit) {
            Some(slot) => Err(StepRuleError::Slot(slot as u32)),
            None => Ok(()),
        }
    }
}

/// Mix only a positive aril into the behavior seed, never into startup's seed
pub fn behavior_seed(seed: u64, aril: i64) -> u64 {
    seed ^ mix((aril.max(0) as u64).wrapping_mul(GAMMA))
}

/// A behavior's random choices, independent of worker scheduling
pub struct Rng(u64);

impl Rng {
    /// Start the stream at the initial-state choice, even for a singleton
    pub fn for_trace(seed: u64, id: u64) -> Self {
        Self(mix(seed) ^ mix(id.wrapping_add(GAMMA)))
    }

    /// Interleave pruned and failed candidates without disturbing the kept-state stream
    pub fn retries(seed: u64, id: u64) -> Self {
        Self::for_trace(mix(seed ^ RETRY_SEED), id)
    }

    /// Advance the sequence once
    pub fn draw(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(GAMMA);
        mix(self.0)
    }

    /// Uniform choice below a positive bound using multiply and reject
    pub fn below(&mut self, n: u64) -> u64 {
        let mut m = u128::from(self.draw()) * u128::from(n);
        if (m as u64) < n {
            let threshold = n.wrapping_neg() % n;
            while (m as u64) < threshold {
                m = u128::from(self.draw()) * u128::from(n);
            }
        }
        (m >> 64) as u64
    }

    /// Reservoir of one, with no draw for the first kept successor
    pub fn pick(&mut self, n: usize) -> usize {
        (1..n).fold(0, |p, j| if self.below(j as u64 + 1) == 0 { j } else { p })
    }

    /// Uniform Fisher-Yates shuffle, consuming no draw for at most one element
    pub fn shuffle<T>(&mut self, items: &mut [T]) {
        for i in (1..items.len()).rev() {
            let j = self.below(i as u64 + 1) as usize;
            items.swap(i, j);
        }
    }

    /// Uniform action order, consuming no draw when at most one action exists
    #[cfg(any(test, feature = "wire"))]
    pub fn action_order(&mut self, n: usize) -> std::vec::Vec<usize> {
        let mut order: std::vec::Vec<usize> = (0..n).collect();
        self.shuffle(&mut order);
        order
    }

    /// Index among the remaining retries, or the already selected kept state
    pub fn retry(&mut self, kept: usize, other: usize) -> Option<usize> {
        if other == 0 || (kept != 0 && self.below((kept + other) as u64) < kept as u64) {
            None
        } else if other == 1 {
            Some(0)
        } else {
            Some(self.below(other as u64) as usize)
        }
    }
}

/// One step's `candidates` in the order the step tries them. Each group is tried whole, and
/// the first that keeps a successor ends the step, so later groups are never evaluated. None
/// when a candidate's action is not one the rule visits
#[cfg(any(test, feature = "wire"))]
pub fn visiting_order<T>(
    rule: StepRule,
    candidates: std::vec::Vec<T>,
    action: impl Fn(&T) -> u32,
    kept: impl Fn(&T) -> bool,
    rng: &mut Rng,
    retries: &mut Rng,
) -> Option<std::vec::Vec<std::vec::Vec<T>>> {
    use std::vec::Vec;
    match rule {
        StepRule::Successor => {
            let (mut eligible, mut other): (Vec<_>, Vec<_>) =
                candidates.into_iter().partition(|c| kept(c));
            let pick = rng.pick(eligible.len());
            let mut chosen = Vec::new();
            while let Some(i) = retries.retry(eligible.len(), other.len()) {
                chosen.push(other.swap_remove(i));
            }
            if !eligible.is_empty() {
                chosen.push(eligible.swap_remove(pick));
            }
            Some(std::vec![chosen])
        }
        StepRule::Action { actions } => {
            let order = rng.action_order(actions as usize);
            let mut by_action: Vec<Vec<T>> = (0..actions).map(|_| Vec::new()).collect();
            for c in candidates {
                by_action.get_mut(action(&c) as usize)?.push(c);
            }
            Some(
                order
                    .into_iter()
                    .map(|i| core::mem::take(&mut by_action[i]))
                    .collect(),
            )
        }
    }
}

/// Numbers one state's emissions within their TLC actions, in generation order
#[cfg(feature = "wire")]
#[derive(Default)]
pub struct EmissionCounter(Option<(u32, u64)>);

#[cfg(feature = "wire")]
impl EmissionCounter {
    /// The next emission's number within `action`, None for actions out of order
    pub fn number(&mut self, action: u32) -> Option<u64> {
        let emission = match self.0 {
            Some((previous, next)) if previous == action => next,
            Some((previous, _)) if previous > action => return None,
            _ => 0,
        };
        self.0 = Some((action, emission.checked_add(1)?));
        Some(emission)
    }

    /// The next emission's occurrence, None for actions out of order
    pub fn next(
        &mut self,
        action: u32,
        slot: u32,
        cursor: &[u64],
        copy: u32,
    ) -> Option<crate::wire::claim::Occurrence> {
        let emission = self.number(action)?;
        Some(crate::wire::claim::Occurrence {
            action,
            emission,
            slot,
            cursor: cursor.to_vec(),
            copy,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::vec::Vec;

    #[test]
    fn a_device_takes_only_steps_its_tables_hold() {
        let rule = |actions| StepRule::Action { actions };
        assert_eq!(rule(2).device_check(&[0, 1, 1]), Ok(()));
        assert_eq!(rule(1).device_check(&[0, 1]), Err(StepRuleError::Slot(1)));
        for n in [0, MAX_DEVICE_ACTIONS + 1] {
            assert_eq!(rule(n).device_check(&[0]), Err(StepRuleError::Actions(n)));
        }
        assert_eq!(StepRule::Successor.device_check(&[7]), Ok(()));
        assert_eq!(
            StepRule::Successor.device_check(&[0, crate::NO_SLOT]),
            Err(StepRuleError::Slot(1))
        );
    }

    #[test]
    fn a_step_visits_whole_actions_or_single_retries() {
        // (action, kept)
        let row = || std::vec![(0u32, false), (0, true), (1, true), (2, false)];
        let order = |rule, id| {
            let (mut rng, mut retries) = (Rng::for_trace(7, id), Rng::retries(7, id));
            visiting_order(rule, row(), |c| c.0, |c| c.1, &mut rng, &mut retries)
        };
        let want = Rng::for_trace(7, 3).action_order(3);
        let groups = order(StepRule::Action { actions: 3 }, 3).unwrap();
        let by_action = [
            std::vec![(0, false), (0, true)],
            std::vec![(1, true)],
            std::vec![(2, false)],
        ];
        assert_eq!(
            groups,
            want.iter()
                .map(|&a| by_action[a].clone())
                .collect::<Vec<_>>()
        );
        assert_eq!(order(StepRule::Action { actions: 2 }, 3), None);
        for id in 0..32 {
            let groups = order(StepRule::Successor, id).unwrap();
            let (last, before) = groups[0].split_last().unwrap();
            assert!(last.1 && before.iter().all(|c| !c.1) && groups.len() == 1);
        }
    }
}
