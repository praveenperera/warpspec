//! Seeded streams of typed operations and edge-biased argument rows
use super::case::{Case, INTS, boundary, chain, fold};
use warpspec_lir::ir::Int;
/// splitmix64
pub struct Rng(u64);

impl Rng {
    pub fn new(seed: u64) -> Self {
        Rng(seed)
    }

    pub fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    pub fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }

    fn pick<T: Copy>(&mut self, xs: &[T]) -> T {
        xs[self.below(xs.len())]
    }

    /// A value of `i`: an edge value, a small one, or random bits
    fn value(&mut self, i: Int) -> i128 {
        match self.below(4) {
            0 | 1 => self.pick(&boundary(i)),
            2 => i.wrap(self.below(300) as i128 - 150),
            _ => i.wrap(((u128::from(self.next()) << 64) | u128::from(self.next())) as i128),
        }
    }
}

pub fn cases(seed: u64, count: usize, prefix: &str, rows: usize) -> Vec<Case> {
    let mut rng = Rng::new(seed);
    let ops = super::curated::steps();
    (0..count)
        .map(|i| {
            let t = rng.pick(&INTS);
            let n = 3 + rng.below(12);
            let mut program: Vec<_> = (0..n).map(|_| rng.pick(&ops)).collect();
            let rows = (0..rows)
                .map(|_| vec![rng.value(t), rng.value(t)])
                .collect();
            let name = format!("{prefix}{i}");
            if i % 2 == 0 {
                let right = program.split_off(1 + rng.below(n - 1));
                fold(name, t, program, right, rows)
            } else {
                chain(name, t, program, rows)
            }
        })
        .collect()
}
