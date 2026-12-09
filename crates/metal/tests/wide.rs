//! MSL's 128-bit integers, the prelude's two-word `ws_u128` and `ws_i128`, on the Metal GPU:
//! each case is Rust that this test compiles natively (the ground truth, with release
//! semantics spelled out as `wrapping_*`) and the lowering turns into MSL, run on every pair
//! of edge values and on seeded random ones. The GPU's bits must match rustc's and the LIR
//! interpreter's for every row
#![cfg(target_os = "macos")]

use std::path::Path;

use warpspec_lir::interp::{Interp, Value};
use warpspec_lir::ir::Int;
use warpspec_lir::{Dialect, emit, lower};
use warpspec_metal::PRELUDE;
use warpspec_metal::runtime::{Arg, Gpu};

/// A value's bits as rustc's driver prints them: a signed one sign-extended
trait Bits {
    fn bits(self) -> u128;
}

macro_rules! bits {
    ($($t:ty => $via:ty),*) => {
        $(impl Bits for $t {
            fn bits(self) -> u128 {
                self as $via as u128
            }
        })*
    };
}
bits!(u8 => u8, u16 => u16, u32 => u32, u64 => u64, u128 => u128,
      i8 => i128, i16 => i128, i32 => i128, i64 => i128, i128 => i128);

impl Bits for bool {
    fn bits(self) -> u128 {
        u128::from(self)
    }
}

struct Case {
    name: &'static str,
    params: [&'static str; 2],
    native: fn(u128, u128) -> u128,
}

/// Defines each case natively, its source for the lowering, and its table entry
macro_rules! cases {
    ($(fn $name:ident($a:ident: $ta:ident, $b:ident: $tb:ident) -> $r:ident $body:block)*) => {
        #[allow(clippy::all)]
        mod native {
            use super::{K_MIX, K_TABLE};
            $(pub fn $name($a: $ta, $b: $tb) -> $r $body)*
        }
        const SRC: &str = concat!($(stringify!(fn $name($a: $ta, $b: $tb) -> $r $body), "\n"),*);
        const CASES: &[Case] = &[$(Case {
            name: stringify!($name),
            params: [stringify!($ta), stringify!($tb)],
            native: |x, y| native::$name(x as $ta, y as $tb).bits(),
        }),*];
    };
}

const K_MIX: u128 = 0x0123_4567_89ab_cdef_fedc_ba98_7654_3210;
const K_TABLE: [i128; 3] = [i128::MIN, -1, 0x7fff_ffff_ffff_ffff_ffff];
const CONSTS: &str = "const K_MIX: u128 = 0x0123_4567_89ab_cdef_fedc_ba98_7654_3210;\nconst K_TABLE: [i128; 3] = [i128::MIN, -1, 0x7fff_ffff_ffff_ffff_ffff];\n";

// a division guards a zero divisor and MIN / -1 itself, as the IR's Div and Rem exclude them
// and a generated model checks for them before it divides
cases! {
    fn u_add(a: u128, b: u128) -> u128 { a.wrapping_add(b) }
    fn u_sub(a: u128, b: u128) -> u128 { a.wrapping_sub(b) }
    fn u_mul(a: u128, b: u128) -> u128 { a.wrapping_mul(b) }
    fn u_div(a: u128, b: u128) -> u128 { if b == 0 { 7 } else { a / b } }
    fn u_rem(a: u128, b: u128) -> u128 { if b == 0 { 7 } else { a % b } }
    fn u_div_small(a: u128, b: u64) -> u128 { if b == 0 { 7 } else { a / (b as u128) } }
    fn u_div_euclid(a: u128, b: u128) -> u128 { if b == 0 { 7 } else { a.div_euclid(b) ^ a.rem_euclid(b) } }
    fn u_bits(a: u128, b: u128) -> u128 { (a & b) ^ (a | !b) ^ (!a) }
    fn u_shl(a: u128, b: u32) -> u128 { a.wrapping_shl(b) }
    fn u_shr(a: u128, b: u32) -> u128 { a.wrapping_shr(b) }
    fn u_shl_masked(a: u128, b: u128) -> u128 { a << (b as u32 % 128) }
    fn u_shifts_const(a: u128, b: u128) -> u128 { (a << 64) ^ (b >> 64) ^ (a << 1) ^ (b >> 127) ^ (a << 63) ^ (b >> 65) ^ (a >> 0) }
    fn u_cmp(a: u128, b: u128) -> u32 { (a < b) as u32 | ((a <= b) as u32) << 1 | ((a > b) as u32) << 2 | ((a >= b) as u32) << 3 | ((a == b) as u32) << 4 | ((a != b) as u32) << 5 }
    fn u_lt(a: u128, b: u128) -> bool { a < b }
    fn u_min_max(a: u128, b: u128) -> u128 { a.min(b) ^ a.max(b).wrapping_mul(3) }
    fn u_counts(a: u128, b: u128) -> u32 { a.count_ones() + (a.leading_zeros() << 8) + (b.trailing_zeros() << 16) }
    fn u_reverse(a: u128, b: u128) -> u128 { a.reverse_bits() ^ b }
    fn u_neg(a: u128, b: u128) -> u128 { a.wrapping_neg() ^ (0u128.wrapping_sub(b)) }
    fn u_narrow(a: u128, b: u128) -> u64 { (a as u64) ^ ((b as u32) as u64) ^ ((a as u8) as u64) ^ ((b as i64) as u64) }
    fn u_widen(a: u64, b: i64) -> u128 { (a as u128) ^ ((b as u128) << 1) ^ (((a as u32) as u128) << 100) }
    fn u_pack(a: u64, b: u64) -> u128 { let w = (a as u128) | ((b as u128) << 64); (w >> 60) | (w << 68) }
    fn u_unpack(a: u128, b: u32) -> u64 { ((a >> (4 + 8 * (b % 15))) & 0xff) as u64 }
    fn u_field(a: u128, b: u64) -> u128 { ((a & !0xf) | (((b & 0xff) as u128).wrapping_shl(4 + 8 * ((b >> 8) % 15) as u32)) | ((b % 15) as u128)) & 0xfffffffffffffffffffffffffffffff }
    fn u_const(a: u128, b: u128) -> u128 { a ^ K_MIX ^ (b.wrapping_mul(K_MIX)) ^ (K_TABLE[(b % 3) as usize] as u128) }
    fn u_match(a: u128, b: u128) -> u32 { match a { 0 => 1, 5 => 2, 18446744073709551616 => 3, 340282366920938463463374607431768211455 => 4, _ => if b == a { 5 } else { 6 } } }
    fn u_loop(a: u128, b: u32) -> u128 { let mut x = a; let mut i = 0u32; while i < b % 9 { x = x.wrapping_mul(x).wrapping_add(i as u128) ^ (x >> 17); i += 1; } x }
    fn u_to_i(a: u128, b: u128) -> i128 { (a as i128).wrapping_sub(b as i128) }
    fn i_add(a: i128, b: i128) -> i128 { a.wrapping_add(b) }
    fn i_sub(a: i128, b: i128) -> i128 { a.wrapping_sub(b) }
    fn i_mul(a: i128, b: i128) -> i128 { a.wrapping_mul(b) }
    fn i_div(a: i128, b: i128) -> i128 { if b == 0 || (a == i128::MIN && b == -1) { 7 } else { a / b } }
    fn i_rem(a: i128, b: i128) -> i128 { if b == 0 || (a == i128::MIN && b == -1) { 7 } else { a % b } }
    fn i_div_euclid(a: i128, b: i128) -> i128 { if b == 0 || (a == i128::MIN && b == -1) { 7 } else { a.div_euclid(b) } }
    fn i_rem_euclid(a: i128, b: i128) -> i128 { if b == 0 || (a == i128::MIN && b == -1) { 7 } else { a.rem_euclid(b) } }
    fn i_neg(a: i128, b: i128) -> i128 { a.wrapping_neg() ^ b }
    fn i_abs(a: i128, b: i128) -> i128 { if a == i128::MIN { b } else { a.abs() } }
    fn i_shr(a: i128, b: u32) -> i128 { a.wrapping_shr(b) }
    fn i_shl(a: i128, b: u32) -> i128 { a.wrapping_shl(b) }
    fn i_shifts_const(a: i128, b: i128) -> i128 { (a >> 64) ^ (b >> 127) ^ (a >> 1) ^ (b >> 63) ^ (a >> 65) }
    fn i_cmp(a: i128, b: i128) -> u32 { (a < b) as u32 | ((a <= b) as u32) << 1 | ((a > b) as u32) << 2 | ((a >= b) as u32) << 3 | ((a == b) as u32) << 4 }
    fn i_min_max(a: i128, b: i128) -> i128 { a.min(b) ^ a.max(b) }
    fn i_counts(a: i128, b: i128) -> u32 { a.count_ones() + (a.leading_zeros() << 8) + (b.trailing_zeros() << 16) }
    fn i_reverse(a: i128, b: i128) -> i128 { a.reverse_bits() ^ b }
    fn i_narrow(a: i128, b: i128) -> i64 { (a as i64) ^ ((b as i8) as i64) ^ ((a as u32) as i64) }
    fn i_widen(a: i64, b: i8) -> i128 { (a as i128).wrapping_mul(-3) ^ ((b as i128) << 70) }
    fn i_to_u(a: i128, b: i128) -> u128 { (a as u128) >> (b as u32 & 127) }
    fn i_match(a: i128, b: i128) -> i32 { match a { -1 => 1, 0 => 2, -170141183460469231731687303715884105728 => 3, _ => if a < b { 4 } else { 5 } } }
}

/// The edge values: around zero, both halves' boundaries, and the extremes
fn edges() -> Vec<u128> {
    let mut v = vec![
        0,
        1,
        2,
        3,
        7,
        u64::MAX as u128 - 1,
        u64::MAX as u128,
        u64::MAX as u128 + 1,
        u64::MAX as u128 + 2,
        1 << 63,
        (1 << 63) - 1,
        (1 << 63) + 1,
        1 << 64,
        (1 << 64) | (1 << 63),
        1 << 100,
        1 << 126,
        1 << 127,
        (1 << 127) - 1,
        (1 << 127) + 1,
        u128::MAX,
        u128::MAX - 1,
        u128::MAX - (1 << 64),
        0xffff_ffff_0000_0000_ffff_ffff_0000_0000,
        K_MIX,
        64,
        127,
        128,
        65,
    ];
    v.dedup();
    v
}

/// Every pair of edge values, then seeded random pairs that mix half-words and small values
fn rows() -> Vec<(u128, u128)> {
    let e = edges();
    let mut rows: Vec<(u128, u128)> = e
        .iter()
        .flat_map(|&a| e.iter().map(move |&b| (a, b)))
        .collect();
    let mut s = 0x9e37_79b9_7f4a_7c15u64;
    let mut next = move || {
        s ^= s << 13;
        s ^= s >> 7;
        s ^= s << 17;
        s
    };
    for _ in 0..4096 {
        let mut pick = || match next() % 5 {
            0 => u128::from(next() % 300),
            1 => u128::from(next()),
            2 => u128::from(next()) << 64,
            3 => 0u128.wrapping_sub(u128::from(next() % 300)),
            _ => (u128::from(next()) << 64) | u128::from(next()),
        };
        rows.push((pick(), pick()));
    }
    rows
}

fn int(t: &str) -> Int {
    match t {
        "u8" => Int::U8,
        "u16" => Int::U16,
        "u32" => Int::U32,
        "u64" => Int::U64,
        "u128" => Int::U128,
        "i8" => Int::I8,
        "i16" => Int::I16,
        "i32" => Int::I32,
        "i64" => Int::I64,
        "i128" => Int::I128,
        _ => panic!("no integer type {t}"),
    }
}

/// MSL's name for Rust integer type `t`
fn msl(t: &str) -> &'static str {
    match t {
        "u8" => "uchar",
        "u16" => "ushort",
        "u32" => "uint",
        "u64" => "ulong",
        "u128" => "ws_u128",
        "i8" => "char",
        "i16" => "short",
        "i32" => "int",
        "i64" => "long",
        "i128" => "ws_i128",
        "bool" => "bool",
        _ => panic!("no MSL type for {t}"),
    }
}

/// The kernel that calls every case on one row a thread, writing each result's bits as two
/// words: arguments arrive as 128-bit halves, which a narrower parameter truncates as `as` does
fn kernel() -> String {
    let mut k = String::from(
        "inline ws_u128 ws_bits(ws_u128 v) { return v; }
inline ws_u128 ws_bits(ws_i128 v) { return ws_u128_of(v); }
inline ws_u128 ws_bits(ulong v) { return ws_u128_of(v); }
inline ws_u128 ws_bits(long v) { return ws_u128_of(v); }
inline ws_u128 ws_bits(uint v) { return ws_u128_of(ulong(v)); }
inline ws_u128 ws_bits(int v) { return ws_u128_of(long(v)); }
inline ws_u128 ws_bits(bool v) { return ws_u128_of(ulong(v)); }
kernel void ws_wide_cases(device const ulong* rows [[buffer(0)]], device ulong* out [[buffer(1)]],
                          constant uint& n [[buffer(2)]], uint tid [[thread_position_in_grid]]) {
    if (tid >= n) {
        return;
    }
    device const ulong* r = rows + 4 * tid;
",
    );
    let arg = |t: &str, lo: usize| match t {
        "u128" | "i128" => format!("{}(r[{lo}], r[{}])", msl(t), lo + 1),
        _ => format!("{}(r[{lo}])", msl(t)),
    };
    for (c, case) in CASES.iter().enumerate() {
        k.push_str(&format!(
            "    {{\n        ws_u128 v = ws_bits(m_{}({}, {}));\n        out[2 * ({n} * tid + {c})] = v.lo;\n        out[2 * ({n} * tid + {c}) + 1] = v.hi;\n    }}\n",
            case.name,
            arg(case.params[0], 0),
            arg(case.params[1], 2),
            n = CASES.len(),
        ));
    }
    k.push_str("}\n");
    k
}

#[test]
fn wide_integers_match_rustc_and_the_interpreter_on_the_gpu() {
    let base = std::fs::read_to_string(
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../model/gen/ewd998_n3.rs"),
    )
    .expect("read the model");
    let src = format!("{base}\n{CONSTS}\n{SRC}");
    let m = lower(&src).unwrap_or_else(|e| panic!("the cases lower: {e}"));
    assert_eq!(m.widest_int(), 128);
    let code = emit(&m, Dialect::Msl).unwrap_or_else(|b| panic!("MSL takes them: {b}"));
    let program = format!(
        "#define WS_W {}\n{PRELUDE}\n{code}\n{}",
        m.meta.words,
        kernel()
    );

    let gpu = Gpu::new().expect("a Metal device");
    let lib = gpu
        .compile(&program)
        .unwrap_or_else(|e| panic!("{e:#}\n{program}"));
    let k = gpu.kernel(&lib, "ws_wide_cases").expect("the kernel");
    let rows = rows();
    let n = rows.len();
    let input = gpu.buffer(n * 32, "rows").unwrap();
    let out = gpu.buffer(n * CASES.len() * 16, "results").unwrap();
    // SAFETY: nothing is queued on either buffer yet, and each is sized for what is written
    unsafe {
        let words = input.slice_mut::<u64>(4 * n);
        for (i, &(a, b)) in rows.iter().enumerate() {
            words[4 * i..4 * i + 4].copy_from_slice(&[
                a as u64,
                (a >> 64) as u64,
                b as u64,
                (b >> 64) as u64,
            ]);
        }
    }
    let count = n as u32;
    let mut batch = gpu.batch().unwrap();
    batch.dispatch(
        &k,
        &[
            Arg::Buf(&input),
            Arg::Buf(&out),
            Arg::Bytes(&count.to_ne_bytes()),
        ],
        n as u64,
        k.max_threads().min(256),
    );
    batch.finish().expect("the kernel runs");
    // SAFETY: the batch finished, and the buffer holds two words a result
    let got = unsafe { out.slice::<u64>(2 * n * CASES.len()) };

    let it = Interp::new(&m).expect("the constants evaluate");
    let mut bad = Vec::new();
    for (c, case) in CASES.iter().enumerate() {
        let mut fails = 0;
        for (i, &(a, b)) in rows.iter().enumerate() {
            let want = (case.native)(a, b);
            let j = 2 * (CASES.len() * i + c);
            let gpu_bits = u128::from(got[j]) | (u128::from(got[j + 1]) << 64);
            let mut args = case
                .params
                .iter()
                .zip([a, b])
                .map(|(t, v)| Value::int(int(t), v as i128))
                .collect::<Vec<_>>();
            let interp = it
                .call(case.name, &mut args, None)
                .ok()
                .and_then(|v| v.bits());
            if (gpu_bits != want || interp != Some(want)) && fails < 3 {
                fails += 1;
                bad.push(format!(
                    "{}({a:#x}, {b:#x}): rustc {want:#x}, Metal {gpu_bits:#x}, interpreter {interp:x?}",
                    case.name
                ));
            }
        }
    }
    eprintln!(
        "{} cases x {n} rows on {} agree: {}",
        CASES.len(),
        gpu.name(),
        bad.is_empty()
    );
    assert!(bad.is_empty(), "{}", bad.join("\n"));
}
