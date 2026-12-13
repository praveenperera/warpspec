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
            if i.is_multiple_of(20) {
                return recursive(&mut rng, &format!("{prefix}{i}"), rows);
            }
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
// a bounded call cycle with a by-value copy, a boolean and a multi-register result
fn recursive(rng: &mut Rng, name: &str, rows: usize) -> Case {
    let scale = rng.next() | 1;
    let next = if rng.below(2) == 0 { "left" } else { "right" };
    let src = format!(
        r#"
fn {name}_step(x: u64) -> u64 {{
    x.wrapping_mul({scale}u64)
}}
fn {name}_mix(mut x: u64) -> u64 {{
    x = {name}_step(x ^ (x >> 23));
    x = {name}_step(x ^ (x >> 17));
    x = {name}_step(x ^ (x >> 11));
    x = {name}_step(x ^ (x >> 7));
    x = {name}_step(x ^ (x >> 5));
    x ^ (x >> 3)
}}
fn {name}_wide(x: u128, a: &[u64; 3], n: u32) -> u128 {{
    if n == 0 {{ return x; }}
    {name}_wide((x >> 7) ^ (a[0] as u128), a, n - 1)
}}
fn {name}_left(mut a: [u64; 3], n: u32, add: bool) -> (u64, bool) {{
    if n == 0 {{ return (a[0] ^ a[2], add); }}
    a[0] = {name}_mix(a[0]);
    let r = {name}_{next}([a[1], a[2], a[0]], n - 1, !add);
    (r.0.wrapping_add(a[0]), !r.1)
}}
fn {name}_right(a: [u64; 3], n: u32, add: bool) -> (u64, bool) {{
    {name}_left([a[2], a[0], a[1]], n, !add)
}}
fn {name}(x: u64, y: u64) -> u64 {{
    let a = [x, y, {name}_mix(x ^ y)];
    let r = {name}_right(a, (x % 4) as u32, y > x);
    let w = {name}_wide(((y as u128) << 64) | (x as u128), &a, (y % 3) as u32);
    r.0 ^ a[0] ^ (r.1 as u64) ^ w as u64 ^ (w >> 64) as u64
}}
"#
    );
    Case {
        name: name.into(),
        src,
        program: super::case::Program::Recursive {
            scale,
            mutual: next == "right",
        },
        params: vec![Int::U64, Int::U64],
        ret: super::case::Ret::Int(Int::U64),
        rows: (0..rows)
            .map(|k| {
                vec![
                    i128::from(rng.next() & !3) + (k % 4) as i128,
                    rng.value(Int::U64),
                ]
            })
            .collect(),
    }
}
