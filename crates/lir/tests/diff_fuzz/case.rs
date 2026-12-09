//! A test case: one device function in Rust, the argument rows it runs on, and the model
//! around it every backend builds

use warpspec_lir::ir::Int;

pub const INTS: [Int; 10] = [
    Int::I8,
    Int::I16,
    Int::I32,
    Int::I64,
    Int::I128,
    Int::U8,
    Int::U16,
    Int::U32,
    Int::U64,
    Int::U128,
];

/// The integer types every dialect has natively, without MSL's two-word 128-bit structs
pub const NARROW_INTS: [Int; 8] = [
    Int::I8,
    Int::I16,
    Int::I32,
    Int::I64,
    Int::U8,
    Int::U16,
    Int::U32,
    Int::U64,
];

pub fn rust_name(i: Int) -> &'static str {
    match i {
        Int::I8 => "i8",
        Int::I16 => "i16",
        Int::I32 => "i32",
        Int::I64 => "i64",
        Int::I128 => "i128",
        Int::U8 => "u8",
        Int::U16 => "u16",
        Int::U32 => "u32",
        Int::U64 => "u64",
        Int::U128 => "u128",
    }
}

/// A function's result type
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Ret {
    Int(Int),
    Bool,
}

impl Ret {
    pub fn rust(self) -> &'static str {
        match self {
            Ret::Int(i) => rust_name(i),
            Ret::Bool => "bool",
        }
    }
}

/// One device function and its argument rows, each argument wrapped to its parameter's type
/// (a u128 above i128::MAX as its two's-complement twin)
#[derive(Clone, Debug)]
pub struct Case {
    /// The function's name, unique in the batch
    pub name: String,
    /// Its Rust source, with any constants or helpers only it uses
    pub src: String,
    pub params: Vec<Int>,
    pub ret: Ret,
    pub rows: Vec<Vec<i128>>,
}

/// The largest value of `i`, u128's as its twin
pub fn max(i: Int) -> i128 {
    i.max().unwrap_or(-1)
}

/// The edge values of `i`: its extremes and their neighbours, and the values around zero
pub fn boundary(i: Int) -> Vec<i128> {
    let (lo, hi) = (i.min(), max(i));
    let mut v = if i.signed() {
        vec![lo, lo + 1, -2, -1, 0, 1, 2, hi - 1, hi]
    } else {
        // u128's MAX / 2 and the one past it, as twins
        let half = if i == Int::U128 { i128::MAX } else { hi / 2 };
        vec![
            0,
            1,
            2,
            half,
            i.wrap(half.wrapping_add(1)),
            i.wrap(hi.wrapping_sub(1)),
            hi,
        ]
    };
    v.dedup();
    v
}

/// Shift amounts around every width, and the negative and huge ones a mask must tame,
/// wrapped to `i`
pub fn shift_amounts(i: Int) -> Vec<i128> {
    let mut v: Vec<i128> = [
        0,
        1,
        7,
        8,
        15,
        16,
        31,
        32,
        63,
        64,
        127,
        128,
        -1,
        i128::from(i32::MIN),
        i128::from(u32::MAX),
    ]
    .iter()
    .map(|&a| i.wrap(a))
    .collect();
    let mut seen = std::collections::HashSet::new();
    v.retain(|a| seen.insert(*a));
    v
}

/// Rows over every combination of `lists`, at most `cap` of them, spread evenly
pub fn cross(lists: &[Vec<i128>], cap: usize) -> Vec<Vec<i128>> {
    let total: usize = lists.iter().map(Vec::len).product();
    let step = total.div_ceil(cap.max(1)).max(1);
    let mut rows = Vec::new();
    let mut k = 0;
    while k < total {
        let mut rest = k;
        let row = lists
            .iter()
            .map(|l| {
                let v = l[rest % l.len()];
                rest /= l.len();
                v
            })
            .collect();
        rows.push(row);
        k += step;
    }
    rows
}

/// A Rust literal of type `i` with value `v`, suffixed
pub fn rust_lit(i: Int, v: i128) -> String {
    let t = rust_name(i);
    if i.signed() && v == i.min() {
        format!("{t}::MIN")
    } else if v == max(i) {
        format!("{t}::MAX")
    } else if i == Int::U128 && v < 0 {
        format!("{}{t}", v as u128)
    } else if v < 0 {
        format!("(-{}{t})", v.unsigned_abs())
    } else {
        format!("{v}{t}")
    }
}

/// What every batch's model has besides its cases: the items the lowering requires, and
/// the constants and helpers cases share. Every backend builds this text; rustc also gets
/// the driver
pub const PRELUDE: &str = r#"#![allow(dead_code, unused_parens, unused_variables, unused_labels, unused_mut, unused_assignments, unused_braces, unreachable_code, arithmetic_overflow, overflowing_literals, unconditional_panic, clippy::all)]

pub const W: usize = 1;
pub const CHECK_DEADLOCK: bool = false;
pub const INIT_GENERATED: u64 = 0;
pub const INV_EVAL_ERROR: u32 = 1 << 30;
pub const INV_OVERFLOW: u32 = 1 << 29;
pub type State = [u64; W];

pub trait Sink {
    fn generated(&mut self);
    fn emit(&mut self, s: &State);
    fn overflow(&mut self);
}

pub fn successors<S: Sink>(s: &State, sink: &mut S) -> u32 {
    0
}

pub fn invariants_hold(s: &State) -> u32 {
    0
}

pub fn fingerprint(s: &State) -> u64 {
    s[0]
}

const TABLE: [u32; 8] = [0, 1, 0x7fff_ffff, 0x8000_0000, u32::MAX, 12345, 0xdead_beef, 3];
const GRID: [[i16; 3]; 2] = [[-32768, -1, 0], [1, 255, i16::MAX]];
const STEP: u64 = u64::MAX / 3;
const NEG: i8 = -100;
const FLAG: bool = !false;

fn h_bump(x: &mut u32, by: u32) {
    *x = x.wrapping_add(by) ^ (by >> 3);
}

fn h_put(a: &mut [u64; 4], i: u64, v: u64) {
    a[(i % 4) as usize] ^= v;
}

fn h_mix(a: u64, b: u64) -> u64 {
    (a ^ (b << 7) ^ (b >> 3)).wrapping_mul(0x9e37_79b9_7f4a_7c15)
}

fn h_sum(a: &[u64; 4]) -> u64 {
    a[0].wrapping_add(a[1]).wrapping_add(a[2]).wrapping_add(a[3])
}

fn h_pair(x: i32) -> (i32, bool) {
    (x.wrapping_mul(3), x < 0)
}

fn h_neg8(x: &mut i8) {
    *x = x.wrapping_neg();
}
"#;
