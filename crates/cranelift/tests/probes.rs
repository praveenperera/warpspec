//! Edge cases of Rust's integer semantics, each a probe function compiled twice: by rustc into
//! this test, and from its source through the lowering and Cranelift. Every probe runs on a grid
//! of boundary and random operands, and the two builds must agree bit for bit

// the probes spell operations as generated models do, in the subset the lowering accepts,
// which lacks the methods these lints suggest
#![allow(
    clippy::cast_abs_to_unsigned,
    clippy::deref_addrof,
    clippy::manual_abs_diff,
    clippy::manual_is_multiple_of
)]

use std::panic::{AssertUnwindSafe, catch_unwind};

use warpspec_cranelift::compile_functions;

/// Defines each probe as Rust and keeps its source and names, so the test can compile the same
/// text with Cranelift
macro_rules! probes {
    ($(fn $name:ident($a:ident: u64, $b:ident: u64) -> u64 $body:block)*; $($item:item)*) => {
        $(fn $name($a: u64, $b: u64) -> u64 $body)*
        $($item)*
        const PROBES: &str = concat!(
            $("fn ", stringify!($name), "(", stringify!($a), ": u64, ", stringify!($b),
              ": u64) -> u64 ", stringify!($body), "\n",)*
            $(stringify!($item), "\n",)*
        );
        const NAMES: &[&str] = &[$(stringify!($name)),*];
        const FNS: &[fn(u64, u64) -> u64] = &[$($name),*];
    };
}

probes! {
    // wrapping arithmetic at every width, through the methods and through plain operators
    fn p_add_u8(a: u64, b: u64) -> u64 { (a as u8).wrapping_add(b as u8) as u64 }
    fn p_sub_i8(a: u64, b: u64) -> u64 { (a as i8).wrapping_sub(b as i8) as u64 }
    fn p_mul_u8(a: u64, b: u64) -> u64 { (a as u8).wrapping_mul(b as u8) as u64 }
    fn p_mul_i8(a: u64, b: u64) -> u64 { (a as i8).wrapping_mul(b as i8) as i64 as u64 }
    fn p_mul_u16(a: u64, b: u64) -> u64 { (a as u16).wrapping_mul(b as u16) as u64 }
    fn p_mul_i16(a: u64, b: u64) -> u64 { (a as i16).wrapping_mul(b as i16) as u64 }
    fn p_add_i32(a: u64, b: u64) -> u64 { (a as i32).wrapping_add(b as i32) as i64 as u64 }
    fn p_mul_u32(a: u64, b: u64) -> u64 { (a as u32).wrapping_mul(b as u32) as u64 }
    fn p_mul_i64(a: u64, b: u64) -> u64 { (a as i64).wrapping_mul(b as i64) as u64 }
    fn p_neg_i16(a: u64, b: u64) -> u64 { (a as i16).wrapping_neg() as u64 ^ b }
    fn p_ops_u64(a: u64, b: u64) -> u64 { (a & 0xffff) + (b & 0xffff) * 3 - (a & 0xff) }
    fn p_ops_i32(a: u64, b: u64) -> u64 { let x = (a as i16) as i32; let y = (b as i16) as i32; (x * y - x + y) as u64 }
    fn p_bits(a: u64, b: u64) -> u64 { (a ^ b) | (!a & b) | (a & !0xf0) }

    // shifts: wrapping methods mask the amount, plain shifts take one in range
    fn p_shl_u8(a: u64, b: u64) -> u64 { (a as u8).wrapping_shl(b as u32) as u64 }
    fn p_shr_i8(a: u64, b: u64) -> u64 { (a as i8).wrapping_shr(b as u32) as u64 }
    fn p_shl_u16(a: u64, b: u64) -> u64 { (a as u16).wrapping_shl(b as u32) as u64 }
    fn p_shr_i32(a: u64, b: u64) -> u64 { (a as i32).wrapping_shr(b as u32) as u64 }
    fn p_shl_u64(a: u64, b: u64) -> u64 { a.wrapping_shl(b as u32) }
    fn p_shr_i64(a: u64, b: u64) -> u64 { ((a as i64) >> (b & 63)) as u64 }
    fn p_shr_u64(a: u64, b: u64) -> u64 { a >> (b % 64) }
    fn p_shl_i16(a: u64, b: u64) -> u64 { ((a as i16) << (b & 15)) as u64 }

    // 128-bit arithmetic, division through the runtime helper included
    fn p_mul_u128(a: u64, b: u64) -> u64 { let p = (a as u128).wrapping_mul(b as u128 | 1 << 70); (p >> 64) as u64 ^ p as u64 }
    fn p_add_i128(a: u64, b: u64) -> u64 { let s = (a as i64 as i128).wrapping_add((b as i128) << 63); (s >> 60) as u64 }
    fn p_div_u128(a: u64, b: u64) -> u64 { let x = (a as u128) << 64 | b as u128; (x / (b as u128 | 1 << 65)) as u64 }
    fn p_rem_i128(a: u64, b: u64) -> u64 { let x = (a as i64 as i128) << 40; (x % (b as i64 as i128)) as u64 }
    fn p_euclid_i128(a: u64, b: u64) -> u64 { let x = (a as i64 as i128) * 3; (x.div_euclid(b as i8 as i128) ^ x.rem_euclid(b as i8 as i128)) as u64 }
    fn p_cmp_i128(a: u64, b: u64) -> u64 { let x = (a as i64 as i128) << 64; let y = (b as i64 as i128) << 64; ((x < y) as u64) | ((x as u128 > y as u128) as u64) << 1 }
    fn p_shift_u128(a: u64, b: u64) -> u64 { let x = (a as u128) << 64 | b as u128; (x.wrapping_shl(b as u32) >> 64) as u64 ^ (x >> (a % 128)) as u64 }
    fn p_count_u128(a: u64, b: u64) -> u64 { let x = (a as u128) << 64 | b as u128; (x.count_ones() + x.leading_zeros() * 256 + x.trailing_zeros() * 65536) as u64 }

    // division and remainder, truncating and Euclidean, at both signs
    fn p_div_i64(a: u64, b: u64) -> u64 { ((a as i64) / (b as i64)) as u64 }
    fn p_rem_i64(a: u64, b: u64) -> u64 { ((a as i64) % (b as i64)) as u64 }
    fn p_div_u32(a: u64, b: u64) -> u64 { ((a as u32) / (b as u32)) as u64 ^ ((a as u32) % (b as u32)) as u64 }
    fn p_div_euclid_i64(a: u64, b: u64) -> u64 { (a as i64).div_euclid(b as i64) as u64 }
    fn p_rem_euclid_i64(a: u64, b: u64) -> u64 { (a as i64).rem_euclid(b as i64) as u64 }
    fn p_euclid_i8(a: u64, b: u64) -> u64 { ((a as i8).div_euclid(b as i8) as u8 as u64) << 8 | (a as i8).rem_euclid(b as i8) as u8 as u64 }
    fn p_euclid_i32(a: u64, b: u64) -> u64 { ((a as i32).div_euclid(b as i32) as u32 as u64) << 32 | (a as i32).rem_euclid(b as i32) as u32 as u64 }
    fn p_euclid_u16(a: u64, b: u64) -> u64 { ((a as u16).div_euclid(b as u16) as u64) << 16 | (a as u16).rem_euclid(b as u16) as u64 }
    fn p_rem_euclid_lit(a: u64, b: u64) -> u64 { (a as i64 % 1000 - 500).rem_euclid(7) as u64 ^ b }

    // signed remainders at every width, whose MIN % -1 must panic as the quotient does
    fn p_rem_i8(a: u64, b: u64) -> u64 { ((a as i8) % (b as i8)) as u64 }
    fn p_rem_i16(a: u64, b: u64) -> u64 { ((a as i16) % (b as i16)) as u64 }
    fn p_rem_i32(a: u64, b: u64) -> u64 { ((a as i32) % (b as i32)) as u64 }
    fn p_rem_euclid_i8(a: u64, b: u64) -> u64 { (a as i8).rem_euclid(b as i8) as u64 }
    fn p_rem_euclid_i16(a: u64, b: u64) -> u64 { (a as i16).rem_euclid(b as i16) as u64 }
    fn p_rem_euclid_i32(a: u64, b: u64) -> u64 { (a as i32).rem_euclid(b as i32) as u64 }
    fn p_div_euclid_i16(a: u64, b: u64) -> u64 { (a as i16).div_euclid(b as i16) as u64 }
    fn p_rem_i128_min(a: u64, b: u64) -> u64 { (((a as i128) << 64) % (b as i64 as i128)) as u64 }
    fn p_rem_euclid_i128(a: u64, b: u64) -> u64 { ((a as i128) << 64).rem_euclid(b as i64 as i128) as u64 }

    // bit counts at narrow widths, where the operand is not a full register
    fn p_count_u8(a: u64, b: u64) -> u64 { let x = a as u8; (x.count_ones() | x.leading_zeros() << 8 | x.trailing_zeros() << 16) as u64 ^ b }
    fn p_count_i16(a: u64, b: u64) -> u64 { let x = a as i16; (x.count_ones() | x.leading_zeros() << 8 | x.trailing_zeros() << 16) as u64 ^ b }
    fn p_count_u32(a: u64, b: u64) -> u64 { let x = a as u32; (x.count_ones() | x.leading_zeros() << 8 | x.trailing_zeros() << 16) as u64 ^ b }
    fn p_count_i64(a: u64, b: u64) -> u64 { let x = a as i64; (x.count_ones() | x.leading_zeros() << 8 | x.trailing_zeros() << 16) as u64 ^ b }
    fn p_reverse_u64(a: u64, b: u64) -> u64 { a.reverse_bits() ^ b }
    fn p_reverse_i32(a: u64, b: u64) -> u64 { (a as i32).reverse_bits() as i64 as u64 ^ b }
    fn p_reverse_u8(a: u64, b: u64) -> u64 { (a as u8).reverse_bits() as u64 ^ b }
    fn p_reverse_u128(a: u64, b: u64) -> u64 { let x = (a as u128) << 64 | b as u128; let r = x.reverse_bits(); (r >> 64) as u64 ^ r as u64 }

    // casts: truncation, sign and zero extension, bool
    fn p_casts(a: u64, b: u64) -> u64 { (a as i8 as i64 as u64) ^ (a as u16 as i32 as u64) << 1 ^ (b as i32 as u64) ^ ((a > b) as u64) << 63 }
    fn p_cast_narrow(a: u64, b: u64) -> u64 { ((a as i32 as i16 as u8 as i64) - (b as u8 as i8 as i64)) as u64 }

    // min, max and abs, abs wrapping at the most negative value
    fn p_min_max(a: u64, b: u64) -> u64 { (a as i64).min(b as i64) as u64 ^ (a as u16).max(b as u16) as u64 }
    fn p_abs(a: u64, b: u64) -> u64 { (a as i64).abs() as u64 ^ ((b as i8).abs() as u8 as u64) << 1 }

    // comparisons, signed and unsigned, and short-circuit logic
    fn p_cmp(a: u64, b: u64) -> u64 { ((a as i32) < (b as i32)) as u64 | (((a as u32) < (b as u32)) as u64) << 1 | (((a as i8) >= (b as i8)) as u64) << 2 | ((a == b) as u64) << 3 }
    fn p_logic(a: u64, b: u64) -> u64 { ((a != 0 && b / a > 2) || (b == 0 && a % 3 == 1)) as u64 }

    // constants, through a reference and by index
    fn p_ref_const(a: u64, b: u64) -> u64 { let r = &TABLE; r[(a % 5) as usize] ^ *(&LIMIT) as u64 ^ b }
    fn p_const_index(a: u64, b: u64) -> u64 { TABLE[(a % 5) as usize].wrapping_add((TUPLE.1 as u64).wrapping_mul(b)) }

    // a constant read at a computed index, guarded so it runs only in bounds, in a loop the
    // read must not be hoisted out of
    fn p_guarded_table(a: u64, b: u64) -> u64 { let mut s = 0u64; let mut k = 0u64; while k < 3 { if a < 5 { s = s.wrapping_add(TABLE[a as usize]); } s ^= b; k += 1; } s }
    // a local written only through a borrow inside an index is not fixed at its `let`
    fn p_bump_index(_a: u64, _b: u64) -> u64 { let mut t = [0u64; 2]; let mut i: u64 = 0; t[bumpi(&mut i)] = 5; let c: bool = i == 1; if c { t[0] + 1 } else { t[0] } }

    // arrays and tuples: indexed reads and writes, comparison, copies
    fn p_array(a: u64, b: u64) -> u64 { let mut x = [0u8; 9]; let mut i = 0; while i < 9 { x[i] = (a >> (i * 7)) as u8; i += 1; } x[(b % 9) as usize] = 7; let y = x; let mut s = 0u64; i = 0; while i < 9 { s = s * 131 + y[i] as u64; i += 1; } s }
    fn p_array_cmp(a: u64, b: u64) -> u64 { let x = [a as u8, (a >> 8) as u8, (a >> 16) as u8]; let y = [b as u8, (b >> 8) as u8, (b >> 16) as u8]; (x < y) as u64 | ((x == y) as u64) << 1 | ((x >= y) as u64) << 2 }
    fn p_tuple(a: u64, b: u64) -> u64 { let mut t: (u16, i8, [u64; 2]) = (a as u16, b as i8, [a, b]); t.2[1] ^= a; t.0 = t.0.wrapping_add(1); (t.0 as u64).wrapping_add(t.1 as u64).wrapping_add(t.2[1]) }
    fn p_nested(a: u64, b: u64) -> u64 { let mut g = [[0u32; 4]; 4]; g[(a % 4) as usize][(b % 4) as usize] = a as u32; g[(b % 4) as usize][(a % 4) as usize] += 3; let mut s = 0u64; for_rows(&g, &mut s); s }

    // control flow: loops with break and continue, labeled exits, match
    fn p_loop(a: u64, b: u64) -> u64 { let mut x = a; let mut n = 0u64; loop { if x == 0 || n == 64 { break; } x &= x - 1; n += 1; if n % 2 == 0 { continue; } n += b & 1; } n }
    fn p_labeled(a: u64, b: u64) -> u64 { let r: u64 = 'done: { let mut i = 0u64; while i < 64 { if (a >> i) & 1 == 1 && (b >> i) & 1 == 1 { break 'done i; } i += 1; } 99 }; r }
    fn p_match(a: u64, b: u64) -> u64 { match a % 7 { 0 => b, 1 | 2 => b + 1, 3 => { let t = b ^ 5; t * 2 } 6 => 0, _ => a } }
    fn p_match_i8(a: u64, b: u64) -> u64 { match a as i8 { -128 => 1, -1 => 2, 0 => 3, 127 => 4, _ => b } }
    fn p_block_expr(a: u64, b: u64) -> u64 { let x: u64 = { let y = a ^ b; if y > 100 { y - 100 } else { 100 - y } }; x }

    // calls: by value, through &mut, with early returns
    fn p_calls(a: u64, b: u64) -> u64 { let mut acc = [a, b]; bump(&mut acc, 3); bump(&mut acc, (b % 5) as u32); clamp(acc[0]) ^ clamp(acc[1]) }
    ;
    const TABLE: [u64; 5] = [1, u64::MAX, 1 << 63, 0x0123_4567_89ab_cdef, 0];
    const LIMIT: i32 = -5;
    const TUPLE: (u8, i16) = (3, -2);
    fn for_rows(g: &[[u32; 4]; 4], s: &mut u64) { let mut i = 0; while i < 4 { let mut j = 0; while j < 4 { *s = *s * 7 + g[i][j] as u64; j += 1; } i += 1; } }
    fn bump(x: &mut [u64; 2], k: u32) { if k == 0 { return; } x[0] = x[0].wrapping_mul(k as u64).wrapping_add(x[1]); x[1] ^= x[0] >> k; }
    fn bumpi(i: &mut u64) -> usize { *i += 1; 0 }
    fn clamp(x: u64) -> u64 { if x > 1 << 40 { return 1 << 40; } x }
}

/// A small deterministic generator, so a failure reproduces
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
}

/// Boundary values of every width at both signs, then random ones
fn operands() -> Vec<u64> {
    let mut v = vec![0, 1, 2, 3, 5, 7, 8, 9, 63, 64, 65, 127, 128];
    for bits in [8u32, 16, 32, 64] {
        let max = u64::MAX >> (64 - bits);
        let min_signed = 1u64 << (bits - 1);
        v.extend([max, max - 1, min_signed, min_signed - 1, min_signed + 1]);
        // the same values sign-extended, as a narrow negative widened
        v.extend([max, min_signed].map(|x| ((x << (64 - bits)) as i64 >> (64 - bits)) as u64));
    }
    v.extend([-2i64, -3, -7, -100, -1000].map(|x| x as u64));
    let mut rng = Rng(0x2545_f491_4f6c_dd1d);
    v.extend((0..40).map(|_| rng.next()));
    v.extend((0..20).map(|_| rng.next() % 300));
    v.sort_unstable();
    v.dedup();
    v
}

#[test]
fn probes_match_rustc_bit_for_bit() {
    let src = format!(
        "{}\n{PROBES}",
        std::fs::read_to_string(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../model/gen/ewd998_n3.rs"
        ))
        .expect("read the model")
    );
    let m = warpspec_lir::lower(&src).expect("lowers");
    let jit = compile_functions(&m, NAMES).unwrap_or_else(|e| panic!("{e}"));
    let ops = operands();
    let prev = std::panic::take_hook();
    std::panic::set_hook(Box::new(|_| {}));
    let mut mismatches = Vec::new();
    let (mut checked, mut skipped) = (0u64, 0u64);
    for (&name, &rustc) in NAMES.iter().zip(FNS) {
        let ptr = jit.ptr(name).expect("compiled");
        // SAFETY: every probe takes two u64s and returns one, the signature it was compiled
        // with, and `jit` outlives the calls
        let f = unsafe { std::mem::transmute::<*const u8, extern "C" fn(u64, u64) -> u64>(ptr) };
        let before = checked;
        for &a in &ops {
            for &b in &ops {
                // division by zero and overflowing division panic in rustc and trap in the
                // compiled code; plain arithmetic that overflows panics in this debug build
                let Ok(want) = catch_unwind(AssertUnwindSafe(|| rustc(a, b))) else {
                    skipped += 1;
                    continue;
                };
                let got = f(a, b);
                if got != want && mismatches.len() < 20 {
                    mismatches.push(format!(
                        "{name}({a:#x}, {b:#x}): cranelift {got:#x}, rustc {want:#x}"
                    ));
                }
                checked += 1;
            }
        }
        // a probe that panics in rustc on most operands would compare almost nothing
        let calls = (ops.len() * ops.len()) as u64;
        if (checked - before) * 2 < calls {
            mismatches.push(format!(
                "{name}: only {} of {calls} calls compared",
                checked - before
            ));
        }
    }
    std::panic::set_hook(prev);
    eprintln!(
        "{} probes, {checked} calls agree, {skipped} panic in rustc",
        NAMES.len()
    );
    assert!(mismatches.is_empty(), "{}", mismatches.join("\n"));
    assert!(checked > 100_000, "{checked}");
}

#[test]
fn errors_name_the_item_and_the_reason() {
    let base = std::fs::read_to_string(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../model/gen/ewd998_n3.rs"
    ))
    .expect("read the model");
    let lower = |extra: &str| warpspec_lir::lower(&format!("{base}\n{extra}")).expect("lowers");

    // every call is inlined, so recursion cannot compile; the path of calls leads to it
    let m = lower(
        "fn down(x: u64) -> u64 { if x == 0 { return 0; } down(x - 1) }\n\
         fn p_rec(a: u64, b: u64) -> u64 { down(a) + b }",
    );
    let e = compile_functions(&m, &["p_rec"])
        .err()
        .expect("recursion fails");
    assert_eq!(e.to_string(), "p_rec: down: a recursive call of down");

    let e = compile_functions(&m, &["p_missing"])
        .err()
        .expect("no such function");
    assert_eq!(e.to_string(), "p_missing: the model has no such function");

    // a model must export its three entry points with the host's signatures
    let mut m = lower("");
    m.funcs.retain(|f| f.name != "fingerprint");
    // ewd998_n3 checks pruned states, which compile alone refuses before the entry points
    let e = warpspec_cranelift::CompiledModel::compile_skipping_pruned_checks(&m)
        .err()
        .expect("no fingerprint");
    assert_eq!(e.to_string(), "fingerprint: the model has no such function");
}

/// The ewd998_n3 model with `extra` appended, lowered
fn lower_with(extra: &str) -> warpspec_lir::ir::Module {
    let base = std::fs::read_to_string(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../model/gen/ewd998_n3.rs"
    ))
    .expect("read the model");
    warpspec_lir::lower(&format!("{base}\n{extra}")).expect("lowers")
}

#[test]
fn malformed_ir_is_refused() {
    // the lowering does no borrow checking, so a write through `&` reaches the backend, which
    // must not mutate the caller's place
    let m = lower_with(
        "fn poke(x: &[u64; 2]) -> u64 { x[0] = 1; x[1] }\n\
         fn p_poke(a: u64, b: u64) -> u64 { let s = [a, b]; poke(&s) }",
    );
    let e = compile_functions(&m, &["p_poke"])
        .err()
        .expect("a write through &");
    assert_eq!(
        e.to_string(),
        "p_poke: poke: a write through the shared reference x"
    );

    let m = lower_with(
        "fn bump2(x: &mut [u64; 2]) { x[0] = 1; }\n\
         fn peek(x: &[u64; 2]) -> u64 { bump2(x); x[0] }\n\
         fn p_peek(a: u64, b: u64) -> u64 { let s = [a, b]; peek(&s) }",
    );
    let e = compile_functions(&m, &["p_peek"])
        .err()
        .expect("&mut of a & place");
    assert_eq!(
        e.to_string(),
        "p_peek: peek: a write through the shared reference x"
    );

    // an emitted state must be exactly as wide as the sink's states, or the stores run past
    // the slot the sink made room for
    let m = lower_with("fn p_emit<S: Sink>(sink: &mut S) { let w = [1u64, 2u64]; sink.emit(&w); }");
    let e = compile_functions(&m, &["p_emit"])
        .err()
        .expect("a wide emit");
    assert_eq!(
        e.to_string(),
        "p_emit: an emitted state of 2 words in a model of 1"
    );
}

/// The probe `p_idx` with its `as usize` taken out, so it indexes with a u128
fn wide_index() -> warpspec_cranelift::CompiledFunctions {
    use warpspec_lir::ir::{ExprKind, Stmt};
    let mut m = lower_with(
        "fn p_idx(a: u64, b: u64) -> u64 { let t = [a, b, 7]; \
         let i: u128 = (a as u128) << 64 | (b as u128); t[i as usize] }",
    );
    let f = m
        .funcs
        .iter_mut()
        .find(|f| f.name == "p_idx")
        .expect("p_idx");
    let Some(Stmt::Return(Some(e))) = f.body.stmts.last_mut() else {
        panic!("p_idx ends in a return");
    };
    let ExprKind::Index(_, i) = &mut e.kind else {
        panic!("p_idx returns an index");
    };
    let ExprKind::Cast(inner) = &i.kind else {
        panic!("the index is a cast");
    };
    **i = (**inner).clone();
    compile_functions(&m, &["p_idx"]).unwrap_or_else(|e| panic!("{e}"))
}

#[test]
fn wide_index_past_u64_traps() {
    let jit = wide_index();
    // SAFETY: p_idx takes two u64s and returns one, and `jit` outlives the calls
    let f = unsafe {
        std::mem::transmute::<*const u8, extern "C" fn(u64, u64) -> u64>(
            jit.ptr("p_idx").expect("compiled"),
        )
    };
    assert_eq!(f(0, 2), 7);
    assert_eq!(f(0, 1), 1);
    if std::env::var_os("PROBE_WIDE_INDEX_CHILD").is_some() {
        // the index 1 << 64 truncates to 0, in bounds, unless the high word is checked
        let v = f(1, 0);
        println!("returned {v}");
        std::process::exit(0);
    }
    // the trap ends the process, so it runs in a child
    let out = std::process::Command::new(std::env::current_exe().expect("the test binary"))
        .args(["--exact", "wide_index_past_u64_traps", "--nocapture"])
        .env("PROBE_WIDE_INDEX_CHILD", "1")
        .output()
        .expect("run the child");
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        !out.status.success() && !stdout.contains("returned"),
        "an index of 1 << 64 did not trap: {:?}, {stdout}",
        out.status
    );
}

/// Calls `probe(a, b)` in a child process and gives whether the call ended the child, as a
/// trap or a panic in a runtime helper does, without returning
fn ends_process(test: &str, probe: &str, a: u64, b: u64) -> bool {
    let out = std::process::Command::new(std::env::current_exe().expect("the test binary"))
        .args(["--exact", test, "--nocapture"])
        .env("PROBE_CHILD_CALL", format!("{probe} {a} {b}"))
        .output()
        .expect("run the child");
    let stdout = String::from_utf8_lossy(&out.stdout);
    !out.status.success() && !stdout.contains("returned")
}

/// In a child `ends_process` started, makes its one call and exits
fn child_call() {
    let Ok(call) = std::env::var("PROBE_CHILD_CALL") else {
        return;
    };
    let mut it = call.split(' ');
    let name = it.next().expect("a probe");
    let [a, b] =
        [it.next(), it.next()].map(|x| x.expect("an operand").parse::<u64>().expect("u64"));
    let m = lower_with(PROBES);
    let jit = compile_functions(&m, &[name]).unwrap_or_else(|e| panic!("{e}"));
    // SAFETY: every probe takes two u64s and returns one, and `jit` outlives the call
    let f = unsafe {
        std::mem::transmute::<*const u8, extern "C" fn(u64, u64) -> u64>(
            jit.ptr(name).expect("compiled"),
        )
    };
    println!("returned {}", f(a, b));
    std::process::exit(0);
}

#[test]
fn overflowing_division_traps() {
    child_call();
    let minus_one = u64::MAX;
    let cases = [
        ("p_rem_i8", 0x80),
        ("p_rem_i16", 0x8000),
        ("p_rem_i32", 0x8000_0000),
        ("p_rem_i64", 1 << 63),
        ("p_rem_euclid_i8", 0x80),
        ("p_rem_euclid_i16", 0x8000),
        ("p_rem_euclid_i32", 0x8000_0000),
        ("p_rem_euclid_i64", 1 << 63),
        ("p_div_euclid_i16", 0x8000),
        ("p_div_euclid_i64", 1 << 63),
        ("p_div_i64", 1 << 63),
        // 128-bit division runs in a Rust helper, whose panic aborts
        ("p_rem_i128_min", 1 << 63),
        ("p_rem_euclid_i128", 1 << 63),
    ];
    let mut wrong = Vec::new();
    for (probe, min) in cases {
        let f = FNS[NAMES.iter().position(|&n| n == probe).expect("a probe")];
        // rustc panics on MIN by -1, so the compiled code must stop too
        let prev = std::panic::take_hook();
        std::panic::set_hook(Box::new(|_| {}));
        let panicked = catch_unwind(|| f(min, minus_one)).is_err();
        std::panic::set_hook(prev);
        assert!(panicked, "{probe}: rustc did not panic");
        if !ends_process("overflowing_division_traps", probe, min, minus_one) {
            wrong.push(probe);
        }
    }
    assert!(wrong.is_empty(), "MIN by -1 did not trap: {wrong:?}");
    // without the overflow the same probe returns
    assert!(!ends_process(
        "overflowing_division_traps",
        "p_rem_i8",
        0x80,
        2
    ));
}
