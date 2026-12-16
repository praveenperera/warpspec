//! Shorthand for building owned values in tests

use warpspec_intern::DynVal;

pub fn int(i: i32) -> DynVal {
    DynVal::Int(i)
}

pub fn s(x: &str) -> DynVal {
    DynVal::Str(x.into())
}

pub fn m(x: &str) -> DynVal {
    DynVal::Model(x.into())
}

pub fn b(x: bool) -> DynVal {
    DynVal::Bool(x)
}

pub fn set(xs: Vec<DynVal>) -> DynVal {
    DynVal::Set(xs)
}

pub fn seq(xs: Vec<DynVal>) -> DynVal {
    DynVal::Seq(xs)
}

pub fn rec(fs: Vec<(&str, DynVal)>) -> DynVal {
    DynVal::Record(fs.into_iter().map(|(n, v)| (n.into(), v)).collect())
}

pub fn func(kv: Vec<(DynVal, DynVal)>) -> DynVal {
    DynVal::Func(kv)
}

pub fn ints(xs: &[i32]) -> Vec<DynVal> {
    xs.iter().map(|&i| int(i)).collect()
}

/// A small deterministic generator, so tests need no dependencies
pub struct Lcg(pub u64);

impl Lcg {
    pub fn next(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        self.0 >> 33
    }

    pub fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }

    pub fn shuffle<T>(&mut self, xs: &mut [T]) {
        for i in (1..xs.len()).rev() {
            let j = self.below(i as u64 + 1) as usize;
            xs.swap(i, j);
        }
    }
}

/// A nested value built from `seed`: sequences of sequences, sets of sequences, records
/// and functions over model values, strings and integers
pub fn nested(seed: u64, depth: u32) -> DynVal {
    let mut r = Lcg(seed);
    build(&mut r, depth)
}

fn build(r: &mut Lcg, depth: u32) -> DynVal {
    if depth == 0 {
        let kind = r.below(4);
        return leaf(r, kind);
    }
    match r.below(6) {
        0 => {
            let kind = r.below(4);
            leaf(r, kind)
        }
        1 => seq((0..r.below(4)).map(|_| build(r, depth - 1)).collect()),
        // a set's members join to one sort, as the core requires of every collection: tuples
        // of one length whose second elements are all of one kind
        2 => {
            let kind = r.below(5);
            set((0..r.below(4) as i32)
                .map(|i| seq(vec![int(i), member(r, kind)]))
                .collect())
        }
        3 => rec(vec![("x", build(r, depth - 1)), ("y", build(r, depth - 1))]),
        4 => {
            let keys = r.below(16);
            func(
                (0..4)
                    .filter(|i| keys >> i & 1 == 1)
                    .map(|i| (int(i), build(r, depth - 1)))
                    .collect(),
            )
        }
        _ => ints_set(r),
    }
}

/// An integer, a string, an untyped model value or a Boolean, by `kind`
fn leaf(r: &mut Lcg, kind: u64) -> DynVal {
    match kind {
        0 => int(r.below(5) as i32 - 1),
        1 => s(["a", "b", "node-1"][r.below(3) as usize]),
        2 => m(["n1", "n2", "n3"][r.below(3) as usize]),
        _ => b(r.below(2) == 0),
    }
}

/// A leaf of `kind`, or for kind 4 a set of integers
fn member(r: &mut Lcg, kind: u64) -> DynVal {
    match kind {
        4 => ints_set(r),
        k => leaf(r, k),
    }
}

fn ints_set(r: &mut Lcg) -> DynVal {
    set((0..r.below(4)).map(|_| int(r.below(6) as i32)).collect())
}
