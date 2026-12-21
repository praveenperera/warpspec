//! SplitMix64 streams shared by the interpreter and compiled walks

fn mix(z: u64) -> u64 {
    let z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    let z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

const GAMMA: u64 = 0x9E37_79B9_7F4A_7C15;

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
        Self::for_trace(mix(seed ^ 0xA5A5_5A5A_5A5A_5A5A), id)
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
