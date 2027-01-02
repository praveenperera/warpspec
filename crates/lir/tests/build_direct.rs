//! The builder primitives a lowering needs to build every expression family straight into an
//! `ir::Module`, with no Rust text in between: value-producing `switch`, `if`, blocks and
//! loops, fall-through switches, pattern tests, guards and fallible results, wide carriers
//! and packed leaves of 12- and 18-word states
//!
//! Each model or function runs on `lir::interp` (raw and optimized), on `rust_emit` output
//! compiled with `rustc -D warnings -C overflow-checks=on`, and on the C-family emitters
//! through a host C++ compiler, and every result is checked against a native reference
//! written independently of the builder

#[path = "support/build_harness.rs"]
mod harness;

use std::collections::{HashMap, HashSet};
use std::ops::Bound;

use harness::{compile_and_run_rust, scratch};
use warpspec_lir::CheckCoverage;
use warpspec_lir::build::state::{self, Leaf};
use warpspec_lir::build::words::{Carrier, mask};
use warpspec_lir::build::{
    BlockBuilder, BuildError, BuildResult, CasePat, ModuleBuilder, StagedArg, StagedLocal,
    StagedVal,
};
use warpspec_lir::interp::{self, Interp, Value};
use warpspec_lir::ir::{ArenaFn, Int, Module, Pass, Ty};
use warpspec_lir::opt::optimize;
use warpspec_lir::{Dialect, RustOptions, emit, emit_rust_with, program_head};

const PRIME: u64 = 0x0000_0100_0000_01b3;
const MIXK: u64 = 0x9e37_79b9_7f4a_7c15;
const SALT_X: u64 = 0x5851_f42d_4c95_7f2d;
const SALT_Y: u64 = 0x1405_7b7e_f767_814f;

fn u64_ty() -> Ty {
    Ty::Int(Int::U64)
}

fn words_ty(n: u64) -> Ty {
    Ty::Array(Box::new(u64_ty()), n)
}

fn u64v(v: u64) -> StagedVal {
    StagedVal::u64(v)
}

fn u32v(v: u32) -> StagedVal {
    StagedVal::u32(v)
}

/// A module of plain functions with the one-word model hooks the C-family emitters need
/// beside them
fn function_module() -> BuildResult<ModuleBuilder> {
    let mut mb = ModuleBuilder::new(CheckCoverage::UNPRUNED);
    mb.set_init(1, vec![0], 1);
    mb.add_u64_const("W", 1)?;
    let st = words_ty(1);
    mb.func("successors", Ty::Int(Int::U32), true, |fb| {
        fb.param("s", st.clone(), Pass::Ref)?;
        fb.body().ret(u32v(0))
    })?;
    mb.func("invariants_hold", Ty::Int(Int::U32), false, |fb| {
        fb.param("s", st.clone(), Pass::Ref)?;
        fb.body().ret(u32v(0))
    })?;
    mb.func("fingerprint", u64_ty(), false, |fb| {
        let s = fb.param("s", st.clone(), Pass::Ref)?;
        let mut b = fb.body();
        b.ret(s.get().index(u64v(0))?)
    })?;
    Ok(mb)
}

fn rust_source(m: &Module) -> String {
    emit_rust_with(
        &harness::probe(m),
        &RustOptions {
            crate_attrs: false,
            emit_abi_helpers: true,
            ..RustOptions::default()
        },
    )
    .expect("emit_rust")
    .code
}

fn call_u64(it: &Interp<'_>, f: &str, args: &mut [Value]) -> u64 {
    let v = it
        .call(f, args, None)
        .unwrap_or_else(|e| panic!("{f}: {e:?}"));
    v.bits().unwrap_or_else(|| panic!("{f} gave {v:?}")) as u64
}

// ---------------------------------------------------------------------------
// Wide carriers
// ---------------------------------------------------------------------------

fn mix(v: u64) -> u64 {
    let v = v.wrapping_mul(MIXK);
    v ^ (v >> 29)
}

/// A carrier value's words, low first, as a native big integer of `64 * n` bits
#[derive(Clone, Debug, PartialEq)]
struct Big(Vec<u64>);

impl Big {
    fn seeded(seed: u64, n: usize, salt: u64) -> Big {
        Big((0..n)
            .map(|i| mix(seed ^ salt.wrapping_mul(i as u64 + 1)))
            .collect())
    }

    fn n(&self) -> usize {
        self.0.len()
    }

    fn room(&self) -> u64 {
        64 * self.n() as u64
    }

    fn zip(&self, o: &Big, f: impl Fn(u64, u64) -> u64) -> Big {
        Big(self.0.iter().zip(&o.0).map(|(a, b)| f(*a, *b)).collect())
    }

    fn not(&self) -> Big {
        Big(self.0.iter().map(|w| !w).collect())
    }

    fn bit(&self, i: u64) -> bool {
        i < self.room() && (self.0[(i / 64) as usize] >> (i % 64)) & 1 == 1
    }

    /// The exact shift by `k` bits, nothing past the width surviving
    fn shift(&self, k: u64, left: bool) -> Big {
        let mut out = vec![0u64; self.n()];
        for i in 0..self.room() {
            let src = if left {
                i.checked_sub(k)
            } else {
                i.checked_add(k)
            };
            if src.is_some_and(|j| self.bit(j)) {
                out[(i / 64) as usize] |= 1 << (i % 64);
            }
        }
        Big(out)
    }

    /// A shift by a dynamic `u32`, as the generator's carriers do: a `u64` or `u128` wraps the
    /// amount, a wider carrier leaves nothing past its width
    fn shift_dyn(&self, s: u32, left: bool) -> Big {
        let k = u64::from(s);
        if self.n() <= 2 {
            self.shift(k % self.room(), left)
        } else {
            self.shift(k, left)
        }
    }

    fn ones(n: usize, bits: u64) -> Big {
        let mut out = vec![0u64; n];
        for i in 0..bits.min(64 * n as u64) {
            out[(i / 64) as usize] |= 1 << (i % 64);
        }
        Big(out)
    }

    fn resized(&self, to: usize) -> Big {
        Big((0..to)
            .map(|i| self.0.get(i).copied().unwrap_or(0))
            .collect())
    }

    fn field(&self, at: u64, width: u32) -> u64 {
        self.shift(at, false).0[0] & mask(width)
    }
}

fn hash_words(h: &mut u64, ws: &[u64]) {
    for w in ws {
        *h = (*h ^ w).wrapping_mul(PRIME);
    }
}

fn shift_consts(n: u32) -> (u32, u32) {
    let room = 64 * n;
    let kl = if room > 64 { 64 * (n / 2) + 13 } else { 13 };
    (kl, room / 2 + 3)
}

fn fields_of(n: u32) -> Vec<(u32, u32)> {
    let room = 64 * n;
    let mut f = vec![(0, 64), (room - 64, 64), (room / 2 - 5, 10), (room - 1, 1)];
    if n >= 2 {
        f.push((61, 8));
        f.push((64 * (n - 1) - 3, 7));
    }
    f
}

const CONV_TARGETS: [u32; 4] = [3, 1, 2, 18];

/// The native reference of `carrier_<n>(seed, s)`
fn ref_carrier(n: u32, seed: u64, s: u32) -> u64 {
    let nn = n as usize;
    let x = Big::seeded(seed, nn, SALT_X);
    let y = Big::seeded(seed, nn, SALT_Y);
    let room = 64 * n;
    let (kl, kr) = shift_consts(n);
    let mut h = seed;
    let lit = |v: u64| {
        let mut b = Big(vec![0; nn]);
        b.0[0] = v;
        b
    };
    for r in [
        x.zip(&y, |a, b| a & b),
        x.zip(&y, |a, b| a | b),
        x.zip(&y, |a, b| a ^ b),
        x.not(),
        x.shift(u64::from(kl), true),
        x.shift(u64::from(kr), false),
        x.shift_dyn(s, true),
        x.shift_dyn(s, false),
        Big::ones(nn, u64::from(s)),
        x.zip(&y.shift(1, true), |a, b| a | b)
            .zip(&lit(5), |a, b| a | b),
        Big::ones(nn, u64::from(room / 3 + 1)),
        Big::ones(nn, u64::from(room - 1)).not(),
        lit(seed),
    ] {
        hash_words(&mut h, &r.0);
    }
    for t in CONV_TARGETS {
        hash_words(&mut h, &x.resized(t as usize).0);
    }
    hash_words(&mut h, &x.resized(18).resized(nn).0);
    for (at, w) in fields_of(n) {
        hash_words(&mut h, &[x.field(u64::from(at), w)]);
    }
    let fd = if n <= 2 {
        x.field(u64::from(s) % u64::from(room), 13)
    } else if s >= room {
        0
    } else {
        x.field(u64::from(s), 13)
    };
    hash_words(&mut h, &[fd, x.0[0] & mask(17), x.0[0]]);
    h
}

/// The words of carrier value `v` in the builder: a `u128` as its low and high halves
fn carrier_words(c: Carrier, v: &StagedVal) -> BuildResult<Vec<StagedVal>> {
    match c.words() {
        1 => Ok(vec![v.clone()]),
        2 => Ok(vec![
            v.clone().cast(Int::U64)?,
            v.clone().shift_right(u32v(64))?.cast(Int::U64)?,
        ]),
        n => (0..n)
            .map(|i| v.clone().index(u64v(u64::from(i))))
            .collect(),
    }
}

fn hash_into(b: &mut BlockBuilder<'_, '_>, h: &StagedLocal, ws: Vec<StagedVal>) -> BuildResult<()> {
    for w in ws {
        let next = h.get().bit_xor(w)?.wrapping_mul(u64v(PRIME))?;
        b.assign_local(h, next)?;
    }
    Ok(())
}

fn hash_carrier(
    b: &mut BlockBuilder<'_, '_>,
    h: &StagedLocal,
    c: Carrier,
    v: StagedVal,
) -> BuildResult<()> {
    let v = b.let_val("hv", v)?.get();
    let ws = carrier_words(c, &v)?;
    hash_into(b, h, ws)
}

fn seeded_carrier(
    b: &mut BlockBuilder<'_, '_>,
    c: Carrier,
    seed: &StagedVal,
    salt: u64,
) -> BuildResult<StagedVal> {
    let mut ws = Vec::new();
    for i in 0..u64::from(c.words()) {
        let t = b.let_val(
            "t",
            seed.clone()
                .bit_xor(u64v(salt.wrapping_mul(i + 1)))?
                .wrapping_mul(u64v(MIXK))?,
        )?;
        ws.push(t.get().bit_xor(t.get().shift_right(u32v(29))?)?);
    }
    match c.words() {
        1 => Ok(ws.remove(0)),
        2 => {
            let hi = ws.remove(1).cast(Int::U128)?.shift_left(u32v(64))?;
            ws.remove(0).cast(Int::U128)?.bit_or(hi)
        }
        _ => StagedVal::array(u64_ty(), ws),
    }
}

fn build_carrier_fn(mb: &mut ModuleBuilder, n: u32) -> BuildResult<()> {
    mb.func(format!("carrier_{n}"), u64_ty(), false, |fb| {
        let seed = fb.param("seed", u64_ty(), Pass::Value)?;
        let s = fb.param("s", Ty::Int(Int::U32), Pass::Value)?;
        let mut b = fb.body();
        let c = Carrier::new(n)?;
        let xv = seeded_carrier(&mut b, c, &seed.get(), SALT_X)?;
        let x = b.let_val("x", xv)?.get();
        let yv = seeded_carrier(&mut b, c, &seed.get(), SALT_Y)?;
        let y = b.let_val("y", yv)?.get();
        let h = b.let_val("h", seed.get())?;
        let room = c.room();
        let (kl, kr) = shift_consts(n);
        let mut results = vec![
            c.and(&mut b, x.clone(), y.clone())?,
            c.or(&mut b, x.clone(), y.clone())?,
            c.xor(&mut b, x.clone(), y.clone())?,
            c.not(&mut b, x.clone())?,
            c.shl(&mut b, x.clone(), kl)?,
            c.shr(&mut b, x.clone(), kr)?,
            c.shl_dyn(&mut b, x.clone(), s.get())?,
            c.shr_dyn(&mut b, x.clone(), s.get())?,
            c.mask_dyn(&mut b, s.get())?,
        ];
        let y1 = c.shl(&mut b, y.clone(), 1)?;
        let five = c.lit(5)?;
        results.push(c.or_all(&mut b, vec![x.clone(), y1, five])?);
        results.push(c.mask(room / 3 + 1)?);
        results.push(c.not_mask(room - 1)?);
        results.push(c.up(seed.get())?);
        for r in results {
            hash_carrier(&mut b, &h, c, r)?;
        }
        for t in CONV_TARGETS {
            let to = Carrier::new(t)?;
            let v = Carrier::conv(c, to, &mut b, x.clone())?;
            hash_carrier(&mut b, &h, to, v)?;
        }
        let wide = Carrier::new(18)?;
        let up = Carrier::conv(c, wide, &mut b, x.clone())?;
        let back = Carrier::conv(wide, c, &mut b, up)?;
        hash_carrier(&mut b, &h, c, back)?;
        let mut scalars = Vec::new();
        for (at, w) in fields_of(n) {
            scalars.push(c.field(&mut b, x.clone(), at, w)?);
        }
        scalars.push(c.field_dyn(&mut b, x.clone(), s.get(), 13)?);
        scalars.push(c.low(x.clone(), 17)?);
        scalars.push(c.down(x)?);
        hash_into(&mut b, &h, scalars)?;
        b.ret(h.get())
    })
}

const CARRIER_WORDS: [u32; 5] = [1, 2, 3, 12, 18];

#[test]
fn wide_carrier_ops_match_a_native_reference_across_backends() {
    let mut mb = function_module().unwrap();
    for n in CARRIER_WORDS {
        build_carrier_fn(&mut mb, n).unwrap_or_else(|e| panic!("carrier_{n}: {e}"));
    }
    let m = mb.finish().unwrap();
    let seeds = [0u64, 1, 0xdead_beef, u64::MAX, 0x8000_0000_0000_0001];
    let mut inputs = Vec::new();
    for seed in seeds {
        for s in [
            0u32,
            1,
            7,
            63,
            64,
            65,
            127,
            128,
            129,
            191,
            192,
            200,
            767,
            768,
            1151,
            1152,
            1200,
            u32::MAX,
        ] {
            inputs.push((seed, s));
        }
    }
    let mut want = Vec::new();
    for &(seed, s) in &inputs {
        for n in CARRIER_WORDS {
            want.push(format!("c{n} {:016x}", ref_carrier(n, seed, s)));
        }
    }
    for (label, module) in [("raw", m.clone()), ("opt", optimize(&m))] {
        let it = Interp::new(&module).expect("interp");
        let mut got = Vec::new();
        for &(seed, s) in &inputs {
            for n in CARRIER_WORDS {
                let v = call_u64(
                    &it,
                    &format!("carrier_{n}"),
                    &mut [
                        Value::Int(Int::U64, i128::from(seed)),
                        Value::Int(Int::U32, i128::from(s)),
                    ],
                );
                got.push(format!("c{n} {v:016x}"));
            }
        }
        assert_eq!(
            got, want,
            "{label} interp disagreed with the native reference"
        );
    }

    let dir = scratch("direct-carriers");
    let calls: String = CARRIER_WORDS
        .iter()
        .map(|n| format!("        println!(\"c{n} {{:016x}}\", m::carrier_{n}(seed, s));\n"))
        .collect();
    let harness = format!(
        "#![allow(dead_code, unused_variables, unused_assignments, unreachable_code, unused_comparisons)]\nmod m {{\n{}\n}}\nfn main() {{\n    for &(seed, s) in &{inputs:?} {{\n{calls}    }}\n}}\n",
        rust_source(&m)
    );
    let rs = dir.join("carriers.rs");
    std::fs::write(&rs, harness).unwrap();
    let out = compile_and_run_rust(&rs, &dir.join("carriers"));
    let lines: Vec<String> = out.lines().map(|l| l.trim().to_string()).collect();
    assert_eq!(lines, want, "rust_emit disagreed with the native reference");

    #[cfg(unix)]
    {
        let code = emit(&harness::gpu(&m), Dialect::Cuda).expect("emit CUDA C++");
        let host = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/host");
        let mut cpp = format!(
            "#include <cstdio>\n#include <cstdint>\n{}#include \"{}\"\n{code}\nint main() {{\n",
            program_head(1, Dialect::Cuda),
            host.join("cuda_prelude.h").display()
        );
        for &(seed, s) in &inputs {
            for n in CARRIER_WORDS {
                cpp.push_str(&format!(
                    "    printf(\"c{n} %016llx\\n\", (unsigned long long)m_carrier_{n}({seed}ull, {s}u));\n"
                ));
            }
        }
        cpp.push_str("    return 0;\n}\n");
        let lines = harness::compile_and_run_cpp(&dir, "carriers", &cpp);
        assert_eq!(lines, want, "CUDA C++ disagreed with the native reference");
    }
    let _ = std::fs::remove_dir_all(&dir);
}

// ---------------------------------------------------------------------------
// 12- and 18-word state models
// ---------------------------------------------------------------------------

const MARKER: u64 = 0xdead;
const FILLER: u64 = 0xa5;

/// The leaves of the wide model, placed across a `w`-word state
struct WideLayout {
    w: u64,
    pc: Leaf,
    marker: Leaf,
    z: Leaf,
    y: Leaf,
    flag: Leaf,
    x: Leaf,
    filler: Leaf,
}

impl WideLayout {
    fn new(w: u64) -> Self {
        let l = |word, off, width| Leaf::new(w, word, off, width).unwrap();
        Self {
            w,
            pc: l(0, 0, 2),
            marker: l(3, 0, 16),
            z: l(5, 61, 3),
            y: l(w / 2, 30, 3),
            flag: l(w - 2, 63, 1),
            x: l(w - 1, 60, 4),
            filler: l(w - 1, 0, 8),
        }
    }

    fn encode(&self, s: (u64, u64, u64, u64, bool)) -> Vec<u64> {
        let mut out = vec![0u64; self.w as usize];
        for (leaf, v) in [
            (self.pc, s.0),
            (self.marker, MARKER),
            (self.z, s.3),
            (self.y, s.2),
            (self.flag, u64::from(s.4)),
            (self.x, s.1),
            (self.filler, FILLER),
        ] {
            out[leaf.word() as usize] |= (v & mask(leaf.width())) << leaf.off();
        }
        out
    }

    fn decode(&self, ws: &[u64]) -> (u64, u64, u64, u64, bool) {
        let get = |l: Leaf| (ws[l.word() as usize] >> l.off()) & mask(l.width());
        (
            get(self.pc),
            get(self.x),
            get(self.y),
            get(self.z),
            get(self.flag) == 1,
        )
    }
}

type Wide = (u64, u64, u64, u64, bool);

/// The native reference of the wide model's successors, Step then Reset
fn ref_successors(s: Wide) -> Vec<Wide> {
    let (pc, x, y, z, _flag) = s;
    let dx = match pc {
        0 => 1,
        1 => 3,
        2 => (x * 2) % 5,
        _ => 0,
    };
    let nx = (x + dx) % 16;
    let (ny, nflag) = match pc {
        0 => (if nx > y { (y + 1) % 8 } else { y }, true),
        1 | 3 => ((y + nx) % 8, false),
        _ => (y, x & 1 == 1),
    };
    let nz = if matches!(pc, 0 | 2..=3) {
        u64::from(nx.count_ones())
    } else {
        z
    };
    let mut out = vec![((pc + 1) % 4, nx, ny, nz, nflag)];
    if matches!(x, 0 | 5..=7 | 15) {
        let k = (0..).find(|k| (x + k) % 3 == 0).unwrap();
        let ry = if pc == 0 { (y + 2) % 8 } else { y };
        out.push((0, k, ry, 0, false));
    }
    out
}

/// Distinct states, generated states and depth of a BFS from the initial state, and the
/// reachable set
fn ref_bfs() -> (u64, u64, u64, HashSet<Wide>) {
    let init = (0, 0, 0, 0, false);
    let mut seen = HashSet::from([init]);
    let mut cur = vec![init];
    let (mut generated, mut depth) = (1u64, 1u64);
    while !cur.is_empty() {
        let mut next = Vec::new();
        for s in cur {
            for t in ref_successors(s) {
                generated += 1;
                if seen.insert(t) {
                    next.push(t);
                }
            }
        }
        if !next.is_empty() {
            depth += 1;
        }
        cur = next;
    }
    (seen.len() as u64, generated, depth, seen)
}

fn build_wide_model(lay: &WideLayout) -> BuildResult<Module> {
    let w = lay.w;
    let st = words_ty(w);
    let mut mb = ModuleBuilder::new(CheckCoverage::UNPRUNED);
    let init = lay.encode((0, 0, 0, 0, false));
    mb.set_init(w, init, 1)
        .set_check_deadlock(true)
        .set_invariants(vec!["MarkerKept".into(), "FillerKept".into()], true);
    mb.add_u64_const("W", w)?;
    mb.add_bool_const("CHECK_DEADLOCK", true)?;
    mb.add_abi_model_consts()?;

    mb.func("fmix", u64_ty(), false, |fb| {
        let x = fb.param("x", u64_ty(), Pass::Value)?;
        let mut b = fb.body();
        b.assign_local(&x, x.get().bit_xor(x.get().shift_right(u32v(30))?)?)?;
        b.assign_local(&x, x.get().wrapping_mul(u64v(0xbf58_476d_1ce4_e5b9))?)?;
        b.assign_local(&x, x.get().bit_xor(x.get().shift_right(u32v(27))?)?)?;
        b.assign_local(&x, x.get().wrapping_mul(u64v(0x94d0_49bb_1331_11eb))?)?;
        b.ret(x.get().bit_xor(x.get().shift_right(u32v(31))?)?)
    })?;

    // every word through a dynamically indexed loop over the whole wide state
    mb.func("fingerprint", u64_ty(), false, |fb| {
        let s = fb.param("s", st.clone(), Pass::Ref)?;
        let mut b = fb.body();
        let h = b.let_val("h", u64v(0x1234))?;
        b.for_range_val("i", u64v(0), u64v(w), |lb, i| {
            let word = s.get().index(i)?;
            let mixed = lb.call("fmix", vec![StagedArg::value(h.get().bit_xor(word)?)])?;
            lb.assign_local(&h, mixed)
        })?;
        b.ret(h.get())
    })?;

    mb.func("invariants_hold", Ty::Int(Int::U32), false, |fb| {
        let s = fb.param("s", st.clone(), Pass::Ref)?;
        let mut b = fb.body();
        let marker_ok = state::read(s.get(), lay.marker)?.eq(u64v(MARKER))?;
        b.guard(marker_ok, |f| f.ret(u32v(1)))?;
        let filler_ok = state::read(s.get(), lay.filler)?.eq(u64v(FILLER))?;
        b.guard(filler_ok, |f| f.ret(u32v(2)))?;
        b.ret(u32v(0))
    })?;

    // delta(pc, x) -> (dx, ok): a fallible helper whose failure the caller propagates
    let pair_ty = Ty::Tuple(vec![u64_ty(), Ty::Bool]);
    mb.func("delta", pair_ty.clone(), false, |fb| {
        let pc = fb.param("pc", u64_ty(), Pass::Value)?;
        let x = fb.param("x", u64_ty(), Pass::Value)?;
        let mut b = fb.body();
        let ok = |v: StagedVal| StagedVal::tuple(vec![v, StagedVal::bool(true)]);
        let r = b.switch_val(pair_ty.clone(), pc.get(), |sw| {
            sw.arm(&[0], |_| Ok(ok(u64v(1))))?;
            sw.arm(&[1], |_| Ok(ok(u64v(3))))?;
            sw.arm(&[2], |a| {
                let t = a.let_val("t", x.get().wrapping_mul(u64v(2))?)?;
                Ok(ok(t.get().rem_trunc(u64v(5))?))
            })?;
            sw.arm(&[3], |_| Ok(ok(u64v(0))))?;
            sw.default(|_| Ok(StagedVal::tuple(vec![u64v(0), StagedVal::bool(false)])))
        })?;
        b.ret(r)
    })?;

    mb.func("successors", Ty::Int(Int::U32), true, |fb| {
        let s = fb.param("s", st.clone(), Pass::Ref)?;
        let mut b = fb.body();
        let n = b.let_val("n", u32v(0))?;
        let pc = b.let_val("pc", state::read(s.get(), lay.pc)?)?;
        let x = b.let_val("x", state::read(s.get(), lay.x)?)?;
        let y = b.let_val("y", state::read(s.get(), lay.y)?)?;
        let z = b.let_val("z", state::read(s.get(), lay.z)?)?;

        // Step
        let fallible = b.call(
            "delta",
            vec![StagedArg::value(pc.get()), StagedArg::value(x.get())],
        )?;
        let dx = b.unwrap_ok("dx", fallible, |f| {
            f.sink_overflow()?;
            f.ret(u32v(0))
        })?;
        let nx = b.let_val("nx", x.get().wrapping_add(dx)?.rem_trunc(u64v(16))?)?;
        let pair = b.switch_val(pair_ty.clone(), pc.get().cast(Int::U32)?, |sw| {
            sw.arm(&[0], |a| {
                let ny = a.if_val(
                    u64_ty(),
                    nx.get().gt(y.get())?,
                    |t| t_inc(t, &y),
                    |_| Ok(y.get()),
                )?;
                Ok(StagedVal::tuple(vec![ny, StagedVal::bool(true)]))
            })?;
            sw.arm(&[1, 3], |_| {
                Ok(StagedVal::tuple(vec![
                    y.get().wrapping_add(nx.get())?.rem_trunc(u64v(8))?,
                    StagedVal::bool(false),
                ]))
            })?;
            sw.default(|_| {
                Ok(StagedVal::tuple(vec![
                    y.get(),
                    x.get().bit_and(u64v(1))?.eq(u64v(1))?,
                ]))
            })
        })?;
        let pair = b.let_val("pair", pair)?;
        let counts = b.matches(
            pc.get(),
            &[
                CasePat::Eq(0),
                CasePat::Range(Bound::Included(2), Bound::Included(3)),
            ],
        )?;
        let nz = b.if_val(
            u64_ty(),
            counts,
            |t| {
                let c = t.let_val("ones", u64v(0))?;
                t.for_range_val("i", u64v(0), u64v(4), |lb, i| {
                    let bit = nx.get().shift_right(i)?.bit_and(u64v(1))?;
                    lb.assign_local(&c, c.get().wrapping_add(bit)?)
                })?;
                Ok(c.get())
            },
            |_| Ok(z.get()),
        )?;
        let nz = b.let_val("nz", nz)?;
        let t = b.let_val("t", s.get())?;
        let next_pc = pc.get().wrapping_add(u64v(1))?.rem_trunc(u64v(4))?;
        state::write(&mut b, t.place(), lay.pc, next_pc)?;
        state::write(&mut b, t.place(), lay.x, nx.get())?;
        state::write(&mut b, t.place(), lay.y, pair.get().field(0)?)?;
        state::write(&mut b, t.place(), lay.z, nz.get())?;
        state::write(&mut b, t.place(), lay.flag, pair.get().field(1)?)?;
        b.sink_generated()?;
        b.sink_emit(t.get())?;
        b.assign_local(&n, n.get().wrapping_add(u32v(1))?)?;

        // Reset
        let enabled = b.matches(
            x.get(),
            &[
                CasePat::Eq(0),
                CasePat::Range(Bound::Included(5), Bound::Included(7)),
                CasePat::Eq(15),
            ],
        )?;
        b.if_then(enabled, |r| {
            let k = r.let_val("k", u64v(0))?;
            let found = r.loop_val(u64_ty(), |lb, l| {
                let hit = x
                    .get()
                    .wrapping_add(k.get())?
                    .rem_trunc(u64v(3))?
                    .eq(u64v(0))?;
                lb.if_then(hit, |ib| ib.exit_val(l, k.get()))?;
                lb.assign_local(&k, k.get().wrapping_add(u64v(1))?)
            })?;
            let found = r.let_val("found", found)?;
            let ny = r.let_val("ny", y.get())?;
            r.switch_unit(pc.get().cast(Int::U32)?, |sw| {
                sw.arm(&[0], |a| {
                    let v = y.get().wrapping_add(u64v(2))?.rem_trunc(u64v(8))?;
                    a.assign_local(&ny, v)
                })?;
                sw.arm(&[1], |_| Ok(()))?;
                sw.default(|_| Ok(()))
            })?;
            let leaves = || {
                vec![
                    (lay.pc, u64v(0)),
                    (lay.marker, u64v(MARKER)),
                    (lay.z, u64v(0)),
                    (lay.y, ny.get()),
                    (lay.flag, StagedVal::bool(false)),
                    (lay.x, found.get()),
                    (lay.filler, u64v(FILLER)),
                ]
            };
            // the same state three ways, as a wide value switch with a wide value if inside:
            // packed from scratch, or `s` with every leaf but the constant ones rewritten
            let flag = state::read(s.get(), lay.flag)?.eq(u64v(1))?;
            let packed = r.switch_val(st.clone(), pc.get().cast(Int::U32)?, |sw| {
                sw.arm(&[0, 1], |a| state::pack(a, w, leaves()))?;
                sw.default(|a| {
                    a.if_val(
                        st.clone(),
                        flag,
                        |t| state::pack(t, w, leaves()),
                        |e| {
                            let u = e.let_val("u", s.get())?;
                            for (leaf, v) in leaves() {
                                state::write(e, u.place(), leaf, v)?;
                            }
                            Ok(u.get())
                        },
                    )
                })
            })?;
            r.sink_generated()?;
            r.sink_emit(packed)?;
            r.assign_local(&n, n.get().wrapping_add(u32v(1))?)
        })?;
        b.ret(n.get())
    })?;
    mb.finish()
}

fn t_inc(b: &mut BlockBuilder<'_, '_>, y: &StagedLocal) -> BuildResult<StagedVal> {
    let v = b.let_val("yi", y.get().wrapping_add(u64v(1))?)?;
    v.get().rem_trunc(u64v(8))
}

#[derive(Default)]
struct Collect {
    out: Vec<Vec<u64>>,
    generated: u64,
    overflow: bool,
}

impl interp::Sink for Collect {
    fn generated(&mut self) {
        self.generated += 1;
    }
    fn overflow(&mut self) {
        self.overflow = true;
    }
    fn emit(&mut self, v: Value) {
        let Value::Array(ws) = v else {
            panic!("emitted {v:?}")
        };
        self.out
            .push(ws.iter().map(|w| w.bits().unwrap() as u64).collect());
    }
    fn pruned(&mut self, _: u32) {}
}

fn state_value(ws: &[u64]) -> Value {
    Value::Array(
        ws.iter()
            .map(|w| Value::Int(Int::U64, i128::from(*w)))
            .collect(),
    )
}

/// A BFS over the model on the interpreter, keyed by its own fingerprint
fn interp_bfs(m: &Module, lay: &WideLayout) -> (u64, u64, u64, HashSet<Wide>) {
    let it = Interp::new(m).expect("interp");
    let fp = |ws: &[u64]| call_u64(&it, "fingerprint", &mut [state_value(ws)]);
    let init = m.meta.init.clone();
    let mut seen: HashMap<u64, Vec<u64>> = HashMap::from([(fp(&init), init.clone())]);
    let mut cur = vec![init];
    let (mut generated, mut depth) = (m.meta.init_generated, 1u64);
    while !cur.is_empty() {
        let mut next = Vec::new();
        for s in cur {
            assert_eq!(
                call_u64(&it, "invariants_hold", &mut [state_value(&s)]),
                0,
                "invariant failed on {s:x?}"
            );
            let mut col = Collect::default();
            let n = it
                .call("successors", &mut [state_value(&s)], Some(&mut col))
                .unwrap();
            assert!(!col.overflow);
            assert_eq!(n.bits(), Some(col.out.len() as u128));
            generated += col.generated;
            for t in col.out {
                // every word a leaf does not own stays zero, so no write spilled
                let mut owned = vec![0u64; lay.w as usize];
                for l in [
                    lay.pc, lay.marker, lay.z, lay.y, lay.flag, lay.x, lay.filler,
                ] {
                    owned[l.word() as usize] |= l.bits();
                }
                for (i, (word, own)) in t.iter().zip(&owned).enumerate() {
                    assert_eq!(word & !own, 0, "word {i} of {t:x?} has stray bits");
                }
                if let std::collections::hash_map::Entry::Vacant(e) = seen.entry(fp(&t)) {
                    e.insert(t.clone());
                    next.push(t);
                }
            }
        }
        if !next.is_empty() {
            depth += 1;
        }
        cur = next;
    }
    let states = seen.values().map(|ws| lay.decode(ws)).collect();
    (seen.len() as u64, generated, depth, states)
}

#[test]
fn wide_state_models_with_value_switches_match_across_backends() {
    let (distinct, generated, depth, states) = ref_bfs();
    assert!(
        distinct > 20,
        "the reference explores too little: {distinct}"
    );
    for w in [12u64, 18] {
        let lay = WideLayout::new(w);
        let m = build_wide_model(&lay).unwrap_or_else(|e| panic!("W={w}: {e}"));
        assert_eq!(m.meta.words, w);
        for (label, module) in [("raw", m.clone()), ("opt", optimize(&m))] {
            let (d, g, dp, got) = interp_bfs(&module, &lay);
            assert_eq!(
                (d, g, dp),
                (distinct, generated, depth),
                "W={w} {label}: interp counts"
            );
            assert_eq!(got, states, "W={w} {label}: interp reachable states");
        }

        let dir = scratch(&format!("direct-wide-{w}"));
        #[cfg(unix)]
        {
            let want = format!(
                "{{\"distinct\":{distinct},\"generated\":{generated},\"depth\":{depth},\"stop\":\"none\",\"code\":0}}"
            );
            for (label, module) in [("raw", m.clone()), ("opt", optimize(&m))] {
                for d in [Dialect::Msl, Dialect::Cuda] {
                    let tag = format!("bfs-{w}-{label}-{d:?}");
                    let line = harness::run_c_host_bfs(&module, d, &dir, &tag);
                    assert_eq!(line, want, "W={w} {label} {d:?}");
                }
            }
        }

        let harness_src = format!(
            r#"#![allow(dead_code, unused_variables, unused_assignments, unreachable_code, unused_comparisons)]
mod m {{
{code}
}}
use std::collections::HashSet;
struct Col {{ out: Vec<m::State>, generated: u64, overflow: bool }}
impl m::Sink for Col {{
    fn generated(&mut self) {{ self.generated += 1; }}
    fn emit(&mut self, s: &m::State) {{ self.out.push(*s); }}
    fn overflow(&mut self) {{ self.overflow = true; }}
    fn pruned(&mut self, _: u32) {{}}
}}
fn main() {{
    let mut seen = HashSet::new();
    let mut cur = vec![m::INIT[0]];
    seen.insert(m::fingerprint(&m::INIT[0]));
    let (mut generated, mut depth) = (m::INIT_GENERATED, 1u64);
    while !cur.is_empty() {{
        let mut next = Vec::new();
        for s in &cur {{
            assert_eq!(m::invariants_hold(s), 0);
            let mut col = Col {{ out: Vec::new(), generated: 0, overflow: false }};
            let _ = m::successors(s, &mut col);
            assert!(!col.overflow);
            generated += col.generated;
            for t in col.out {{
                if seen.insert(m::fingerprint(&t)) {{
                    next.push(t);
                }}
            }}
        }}
        if !next.is_empty() {{ depth += 1; }}
        cur = next;
    }}
    println!("{{}} {{}} {{}}", seen.len(), generated, depth);
}}
"#,
            code = rust_source(&m)
        );
        let rs = dir.join("wide.rs");
        std::fs::write(&rs, harness_src).unwrap();
        let out = compile_and_run_rust(&rs, &dir.join("wide"));
        assert_eq!(
            out.trim(),
            format!("{distinct} {generated} {depth}"),
            "W={w}: rust_emit BFS"
        );
        let _ = std::fs::remove_dir_all(&dir);
    }
}

// ---------------------------------------------------------------------------
// Value control flow on scalars
// ---------------------------------------------------------------------------

fn ref_classify(x: i32) -> u32 {
    u32::from(x < -100)
        | u32::from(matches!(x, -5 | -3..=3 | i32::MAX)) << 1
        | u32::from(x > 10) << 2
        | 1 << 3
}

fn ref_effects(k: u32) -> u64 {
    let mut calls = 0u64;
    let v = if k < 5 {
        calls += 1;
        u64::from(k) * 10
    } else {
        calls += 100;
        7
    };
    let (a, c) = match k {
        0 | 1 => (v + 1, 1u32),
        2 => (v * v, 2),
        7 | 9 => {
            if k == 9 {
                (999, 9)
            } else {
                (v + 7, 7)
            }
        }
        _ => (v, 0),
    };
    match k % 4 {
        0 => calls += 1000,
        1 | 2 if k > 4 => calls += 10_000,
        _ => {}
    }
    a ^ (u64::from(c) << 32) ^ (calls << 40)
}

fn ref_guarded(x: u32) -> u32 {
    if !x.is_multiple_of(2) {
        return 0xffff_ffff;
    }
    let h = x / 2;
    if h >= 1000 {
        return 0xeeee;
    }
    h + 1
}

fn ref_find(x: u64) -> u64 {
    (0..).find(|k| (x.wrapping_add(*k)) % 7 == 3).unwrap()
}

fn ref_sum_even(lo: i16, hi: i16) -> i64 {
    (lo..hi).filter(|v| v % 2 == 0).map(i64::from).sum::<i64>()
}

fn build_scalar_module() -> BuildResult<Module> {
    let mut mb = function_module()?;
    let i32_ty = Ty::Int(Int::I32);
    let u32_ty = Ty::Int(Int::U32);

    mb.func("classify", u32_ty.clone(), false, |fb| {
        let x = fb.param("x", i32_ty.clone(), Pass::Value)?;
        let mut b = fb.body();
        let pats: [&[CasePat]; 4] = [
            &[CasePat::Range(Bound::Unbounded, Bound::Excluded(-100))],
            &[
                CasePat::Eq(-5),
                CasePat::Range(Bound::Included(-3), Bound::Included(3)),
                CasePat::Eq(i128::from(i32::MAX)),
            ],
            &[CasePat::Range(Bound::Excluded(10), Bound::Unbounded)],
            &[CasePat::Any],
        ];
        let acc = b.let_val("acc", u32v(0))?;
        for (bit, p) in pats.iter().enumerate() {
            let hit = b.matches(x.get(), p)?;
            let v = hit.cast(Int::U32)?.shift_left(u32v(bit as u32))?;
            b.assign_local(&acc, acc.get().bit_or(v)?)?;
        }
        b.ret(acc.get())
    })?;

    let pair_ty = Ty::Tuple(vec![u64_ty(), u32_ty.clone()]);
    mb.func("effects", u64_ty(), false, |fb| {
        let k = fb.param("k", u32_ty.clone(), Pass::Value)?;
        let mut b = fb.body();
        let calls = b.let_val("calls", u64v(0))?;
        let v = b.if_val(
            u64_ty(),
            k.get().lt(u32v(5))?,
            |t| {
                t.assign_local(&calls, calls.get().wrapping_add(u64v(1))?)?;
                k.get().cast(Int::U64)?.wrapping_mul(u64v(10))
            },
            |e| {
                e.assign_local(&calls, calls.get().wrapping_add(u64v(100))?)?;
                Ok(u64v(7))
            },
        )?;
        let v = b.let_val("v", v)?;
        let w = b.switch_val(pair_ty.clone(), k.get(), |sw| {
            let label = sw.label();
            sw.arm(&[0, 1], |_| {
                Ok(StagedVal::tuple(vec![
                    v.get().wrapping_add(u64v(1))?,
                    u32v(1),
                ]))
            })?;
            sw.arm(&[2], |a| {
                let sq = a.let_val("sq", v.get().wrapping_mul(v.get())?)?;
                Ok(StagedVal::tuple(vec![sq.get(), u32v(2)]))
            })?;
            sw.arm(&[7, 9], |a| {
                a.guard(k.get().ne(u32v(9))?, |g| {
                    g.exit_val(label, StagedVal::tuple(vec![u64v(999), u32v(9)]))
                })?;
                Ok(StagedVal::tuple(vec![
                    v.get().wrapping_add(u64v(7))?,
                    u32v(7),
                ]))
            })?;
            sw.default(|_| Ok(StagedVal::tuple(vec![v.get(), u32v(0)])))
        })?;
        let w = b.let_val("w", w)?;
        b.switch_unit(k.get().rem_trunc(u32v(4))?, |sw| {
            sw.arm(&[0], |a| {
                a.assign_local(&calls, calls.get().wrapping_add(u64v(1000))?)
            })?;
            sw.arm(&[1, 2], |a| {
                a.if_then(k.get().gt(u32v(4))?, |i| {
                    i.assign_local(&calls, calls.get().wrapping_add(u64v(10_000))?)
                })
            })?;
            sw.default(|_| Ok(()))
        })?;
        let hi = w.get().field(1)?.cast(Int::U64)?.shift_left(u32v(32))?;
        let c = calls.get().shift_left(u32v(40))?;
        b.ret(w.get().field(0)?.bit_xor(hi)?.bit_xor(c)?)
    })?;

    let half_ty = Ty::Tuple(vec![u32_ty.clone(), Ty::Bool]);
    mb.func("half", half_ty, false, |fb| {
        let x = fb.param("x", u32_ty.clone(), Pass::Value)?;
        let mut b = fb.body();
        b.ret(StagedVal::tuple(vec![
            x.get().div_trunc(u32v(2))?,
            x.get().rem_trunc(u32v(2))?.eq(u32v(0))?,
        ]))
    })?;
    mb.func("guarded", u32_ty.clone(), false, |fb| {
        let x = fb.param("x", u32_ty.clone(), Pass::Value)?;
        let mut b = fb.body();
        let r = b.call("half", vec![StagedArg::value(x.get())])?;
        let h = b.unwrap_ok("h", r, |f| f.ret(u32v(0xffff_ffff)))?;
        let h = b.let_val("hv", h)?;
        b.guard(h.get().lt(u32v(1000))?, |f| f.ret(u32v(0xeeee)))?;
        b.ret(h.get().wrapping_add(u32v(1))?)
    })?;

    mb.func("find", u64_ty(), false, |fb| {
        let x = fb.param("x", u64_ty(), Pass::Value)?;
        let mut b = fb.body();
        let k = b.let_val("k", u64v(0))?;
        let found = b.loop_val(u64_ty(), |lb, l| {
            let r = lb.block_val(u64_ty(), |bb| {
                let s = bb.let_val("s", x.get().wrapping_add(k.get())?)?;
                s.get().rem_trunc(u64v(7))
            })?;
            lb.if_then(r.eq(u64v(3))?, |ib| ib.exit_val(l, k.get()))?;
            lb.assign_local(&k, k.get().wrapping_add(u64v(1))?)
        })?;
        b.ret(found)
    })?;

    let i16_ty = Ty::Int(Int::I16);
    mb.func("sum_even", Ty::Int(Int::I64), false, |fb| {
        let lo = fb.param("lo", i16_ty.clone(), Pass::Value)?;
        let hi = fb.param("hi", i16_ty.clone(), Pass::Value)?;
        let mut b = fb.body();
        let acc = b.let_val("acc", StagedVal::i64(0))?;
        b.for_range_val("v", lo.get(), hi.get(), |lb, v| {
            let odd = v
                .clone()
                .rem_trunc(StagedVal::i16(2))?
                .ne(StagedVal::i16(0))?;
            lb.if_then(odd, |ib| ib.continue_loop())?;
            lb.assign_local(&acc, acc.get().wrapping_add(v.cast(Int::I64)?)?)
        })?;
        b.ret(acc.get())
    })?;
    mb.finish()
}

#[test]
fn value_control_flow_primitives_compute_expected_values() {
    let m = build_scalar_module().unwrap();
    let xs: Vec<i32> = vec![
        i32::MIN,
        -1000,
        -101,
        -100,
        -99,
        -5,
        -4,
        -3,
        0,
        3,
        4,
        10,
        11,
        i32::MAX - 1,
        i32::MAX,
    ];
    let ks: Vec<u32> = (0..16).chain([u32::MAX]).collect();
    let gs: Vec<u32> = vec![0, 1, 2, 3, 100, 1998, 1999, 2000, 2002, u32::MAX - 1];
    let fs: Vec<u64> = vec![0, 1, 3, 10, u64::MAX - 3, u64::MAX];
    let ranges: Vec<(i16, i16)> = vec![
        (0, 0),
        (-7, 9),
        (5, 4),
        (i16::MIN, i16::MIN + 9),
        (i16::MAX - 9, i16::MAX),
    ];
    let mut want = Vec::new();
    for &x in &xs {
        want.push(format!("classify {:08x}", ref_classify(x)));
    }
    for &k in &ks {
        want.push(format!("effects {:016x}", ref_effects(k)));
    }
    for &g in &gs {
        want.push(format!("guarded {:08x}", ref_guarded(g)));
    }
    for &f in &fs {
        want.push(format!("find {:016x}", ref_find(f)));
    }
    for &(lo, hi) in &ranges {
        want.push(format!("sum {:016x}", ref_sum_even(lo, hi) as u64));
    }

    for (label, module) in [("raw", m.clone()), ("opt", optimize(&m))] {
        let it = Interp::new(&module).expect("interp");
        let mut got = Vec::new();
        for &x in &xs {
            let v = call_u64(&it, "classify", &mut [Value::int(Int::I32, i128::from(x))]);
            got.push(format!("classify {v:08x}"));
        }
        for &k in &ks {
            let v = call_u64(&it, "effects", &mut [Value::int(Int::U32, i128::from(k))]);
            got.push(format!("effects {v:016x}"));
        }
        for &g in &gs {
            let v = call_u64(&it, "guarded", &mut [Value::int(Int::U32, i128::from(g))]);
            got.push(format!("guarded {v:08x}"));
        }
        for &f in &fs {
            let v = call_u64(&it, "find", &mut [Value::int(Int::U64, i128::from(f))]);
            got.push(format!("find {v:016x}"));
        }
        for &(lo, hi) in &ranges {
            let v = call_u64(
                &it,
                "sum_even",
                &mut [
                    Value::int(Int::I16, i128::from(lo)),
                    Value::int(Int::I16, i128::from(hi)),
                ],
            );
            got.push(format!("sum {v:016x}"));
        }
        assert_eq!(
            got, want,
            "{label} interp disagreed with the native reference"
        );
    }

    let dir = scratch("direct-scalars");
    let src = format!(
        r#"#![allow(dead_code, unused_variables, unused_assignments, unreachable_code, unused_comparisons)]
mod m {{
{code}
}}
fn main() {{
    for &x in &{xs:?} {{ println!("classify {{:08x}}", m::classify(x)); }}
    for &k in &{ks:?} {{ println!("effects {{:016x}}", m::effects(k)); }}
    for &g in &{gs:?} {{ println!("guarded {{:08x}}", m::guarded(g)); }}
    for &f in &{fs:?} {{ println!("find {{:016x}}", m::find(f)); }}
    for &(lo, hi) in &{ranges:?} {{ println!("sum {{:016x}}", m::sum_even(lo, hi) as u64); }}
}}
"#,
        code = rust_source(&m)
    );
    let rs = dir.join("scalars.rs");
    std::fs::write(&rs, src).unwrap();
    let out = compile_and_run_rust(&rs, &dir.join("scalars"));
    let lines: Vec<String> = out.lines().map(|l| l.trim().to_string()).collect();
    assert_eq!(lines, want, "rust_emit disagreed with the native reference");

    #[cfg(unix)]
    {
        let code = emit(&harness::gpu(&m), Dialect::Cuda).expect("emit CUDA C++");
        let host = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/host");
        let mut cpp = format!(
            "#include <cstdio>\n#include <cstdint>\n{}#include \"{}\"\n{code}\nint main() {{\n",
            program_head(1, Dialect::Cuda),
            host.join("cuda_prelude.h").display()
        );
        let i32_lit = |x: i32| {
            if x == i32::MIN {
                "(-2147483647 - 1)".to_string()
            } else {
                format!("{x}")
            }
        };
        for &x in &xs {
            cpp.push_str(&format!(
                "    printf(\"classify %08x\\n\", (unsigned)m_classify({}));\n",
                i32_lit(x)
            ));
        }
        for &k in &ks {
            cpp.push_str(&format!(
                "    printf(\"effects %016llx\\n\", (unsigned long long)m_effects({k}u));\n"
            ));
        }
        for &g in &gs {
            cpp.push_str(&format!(
                "    printf(\"guarded %08x\\n\", (unsigned)m_guarded({g}u));\n"
            ));
        }
        for &f in &fs {
            cpp.push_str(&format!(
                "    printf(\"find %016llx\\n\", (unsigned long long)m_find({f}ull));\n"
            ));
        }
        for &(lo, hi) in &ranges {
            cpp.push_str(&format!(
                "    printf(\"sum %016llx\\n\", (unsigned long long)m_sum_even((short){lo}, (short){hi}));\n"
            ));
        }
        cpp.push_str("    return 0;\n}\n");
        let lines = harness::compile_and_run_cpp(&dir, "scalars", &cpp);
        assert_eq!(lines, want, "CUDA C++ disagreed with the native reference");
    }
    let _ = std::fs::remove_dir_all(&dir);
}

// ---------------------------------------------------------------------------
// Operand effects: once, in order, and only where the value is evaluated
// ---------------------------------------------------------------------------

const ORDER_KS: [u64; 14] = [0, 1, 2, 3, 4, 7, 50, 51, 99, 100, 150, 199, 200, u64::MAX];
const ORDER_Y: [u64; 3] = [MIXK, PRIME, 5];

/// The native reference of `order_trace(k)` and `order_hash(k)`: every traced call appends
/// its tag as one hex digit, and runs only where its operand is evaluated
fn ref_order(k: u64) -> (u64, u64) {
    let mut t = 0u64;
    let push = |t: &mut u64, tag: u64| *t = t.wrapping_mul(16).wrapping_add(tag);
    let mut x = Big(vec![k, k ^ 1, k ^ 2]);
    let y = Big(ORDER_Y.to_vec());
    let zero = Big(vec![0; 3]);
    let mut h = 0x1234u64;
    let m = k < 100 && {
        push(&mut t, 1);
        k <= 50
    };
    hash_words(&mut h, &[u64::from(k >= 100 || m)]);
    let sel = if k.is_multiple_of(2) {
        push(&mut t, 2);
        push(&mut t, 3);
        x.zip(&y, |a, b| a ^ b)
    } else {
        zero.clone()
    };
    hash_words(&mut h, &sel.0);
    let sh = if k < 200 {
        push(&mut t, 4);
        push(&mut t, 5);
        x.shift_dyn((k as u32) & 255, true)
    } else {
        zero.clone()
    };
    hash_words(&mut h, &sh.0);
    let fd = if k >= 2 {
        push(&mut t, 6);
        x.field(60, 8)
    } else {
        0
    };
    hash_words(&mut h, &[fd]);
    let cv = if k != 3 {
        push(&mut t, 7);
        x.resized(5)
    } else {
        Big(vec![0; 5])
    };
    hash_words(&mut h, &cv.0);
    let nt = if k == 1 {
        push(&mut t, 10);
        x.not()
    } else {
        zero
    };
    hash_words(&mut h, &nt.0);
    let md = if k < 5 {
        push(&mut t, 11);
        mask(k as u32)
    } else {
        0
    };
    hash_words(&mut h, &[md]);
    push(&mut t, 8);
    push(&mut t, 9);
    hash_words(&mut h, &[(k.wrapping_add(1) & 0xff) << 4, 0, k & 0xff]);
    let before = t & 0xff;
    push(&mut t, 12);
    hash_words(&mut h, &[k & 0xff, before, 0]);
    let ax = x.zip(&y, |a, b| a & b);
    x = y;
    hash_words(&mut h, &ax.0);
    hash_words(&mut h, &x.0);
    (t, h)
}

/// A function `name(c: &mut u64, tag: u64, v: ty) -> ty` that appends `tag` to the trace in
/// `c` and gives `v` back
fn traced_identity(mb: &mut ModuleBuilder, name: &str, ty: Ty) -> BuildResult<()> {
    mb.func(name, ty.clone(), false, |fb| {
        let c = fb.param("c", u64_ty(), Pass::RefMut)?;
        let tag = fb.param("tag", u64_ty(), Pass::Value)?;
        let v = fb.param("v", ty, Pass::Value)?;
        let mut b = fb.body();
        let next = c.get().wrapping_mul(u64v(16))?.wrapping_add(tag.get())?;
        b.assign(c.place(), next)?;
        b.ret(v.get())
    })
}

/// The order test's body: every carrier helper, pattern test and pack gets operands that
/// call, inside selects and short-circuits that skip them for some `k`
fn build_order_fn(mb: &mut ModuleBuilder, name: &str, give_trace: bool) -> BuildResult<()> {
    mb.func(name, u64_ty(), false, |fb| {
        let k = fb.param("k", u64_ty(), Pass::Value)?;
        let mut b = fb.body();
        let w3 = Carrier::new(3)?;
        let w5 = Carrier::new(5)?;
        let c = b.let_val("c", u64v(0))?;
        let x = b.let_val(
            "x",
            StagedVal::array(
                u64_ty(),
                vec![
                    k.get(),
                    k.get().bit_xor(u64v(1))?,
                    k.get().bit_xor(u64v(2))?,
                ],
            )?,
        )?;
        let y = || StagedVal::array(u64_ty(), ORDER_Y.iter().map(|v| u64v(*v)).collect());
        let h = b.let_val("h", u64v(0x1234))?;
        let call = |b: &BlockBuilder<'_, '_>, f: &str, tag: u64, v: StagedVal| {
            b.call(
                f,
                vec![
                    StagedArg::local_ref(&c),
                    StagedArg::value(u64v(tag)),
                    StagedArg::value(v),
                ],
            )
        };

        let m = call(&b, "tr64", 1, k.get())?;
        let m = b.matches(
            m,
            &[CasePat::Range(Bound::Included(0), Bound::Included(50))],
        )?;
        let hit = StagedVal::any(vec![k.get().ge(u64v(100))?, m])?;
        hash_into(&mut b, &h, vec![hit.cast(Int::U64)?])?;

        let (l, r) = (call(&b, "trw", 2, x.get())?, call(&b, "trw", 3, y()?)?);
        let xo = w3.xor(&mut b, l, r)?;
        let even = k.get().rem_trunc(u64v(2))?.eq(u64v(0))?;
        let sel = StagedVal::select(even, xo, w3.zero())?;
        hash_carrier(&mut b, &h, w3, sel)?;

        let (v, s) = (
            call(&b, "trw", 4, x.get())?,
            call(&b, "tr32", 5, k.get().cast(Int::U32)?.bit_and(u32v(255))?)?,
        );
        let sh = w3.shl_dyn(&mut b, v, s)?;
        let sh = StagedVal::select(k.get().lt(u64v(200))?, sh, w3.zero())?;
        hash_carrier(&mut b, &h, w3, sh)?;

        let v = call(&b, "trw", 6, x.get())?;
        let fd = w3.field(&mut b, v, 60, 8)?;
        let fd = StagedVal::select(k.get().ge(u64v(2))?, fd, u64v(0))?;
        hash_into(&mut b, &h, vec![fd])?;

        let v = call(&b, "trw", 7, x.get())?;
        let cv = Carrier::conv(w3, w5, &mut b, v)?;
        let cv = StagedVal::select(k.get().ne(u64v(3))?, cv, w5.zero())?;
        hash_carrier(&mut b, &h, w5, cv)?;

        let v = call(&b, "trw", 10, x.get())?;
        let nt = w3.not(&mut b, v)?;
        let nt = StagedVal::select(k.get().eq(u64v(1))?, nt, w3.zero())?;
        hash_carrier(&mut b, &h, w3, nt)?;

        let v = call(&b, "tr32", 11, k.get().cast(Int::U32)?)?;
        let md = Carrier::new(1)?.mask_dyn(&mut b, v)?;
        let md = StagedVal::select(k.get().lt(u64v(5))?, md, u64v(0))?;
        hash_into(&mut b, &h, vec![md])?;

        // given out of word order, so the values are bound in the order given
        let (hi, lo) = (
            call(&b, "tr64", 8, k.get())?,
            call(&b, "tr64", 9, k.get().wrapping_add(u64v(1))?)?,
        );
        let pk = state::pack(
            &mut b,
            3,
            vec![(Leaf::new(3, 2, 0, 8)?, hi), (Leaf::new(3, 0, 4, 8)?, lo)],
        )?;
        hash_carrier(&mut b, &h, w3, pk)?;

        // the trace `c` is read for word 1 before the call that appends to it
        let later = call(&b, "tr64", 12, k.get())?;
        let pk = state::pack(
            &mut b,
            3,
            vec![
                (Leaf::new(3, 1, 0, 8)?, c.get()),
                (Leaf::new(3, 0, 0, 8)?, later),
            ],
        )?;
        hash_carrier(&mut b, &h, w3, pk)?;

        // `x` is read before the call that assigns it
        let set = b.call(
            "setw",
            vec![StagedArg::local_ref(&x), StagedArg::value(y()?)],
        )?;
        let ax = w3.and(&mut b, x.get(), set)?;
        hash_carrier(&mut b, &h, w3, ax)?;
        hash_carrier(&mut b, &h, w3, x.get())?;
        b.ret(if give_trace { c.get() } else { h.get() })
    })
}

fn build_order_module() -> BuildResult<Module> {
    let mut mb = function_module()?;
    traced_identity(&mut mb, "tr64", u64_ty())?;
    traced_identity(&mut mb, "tr32", Ty::Int(Int::U32))?;
    traced_identity(&mut mb, "trw", words_ty(3))?;
    mb.func("setw", words_ty(3), false, |fb| {
        let x = fb.param("x", words_ty(3), Pass::RefMut)?;
        let v = fb.param("v", words_ty(3), Pass::Value)?;
        let mut b = fb.body();
        b.assign(x.place(), v.get())?;
        b.ret(v.get())
    })?;
    build_order_fn(&mut mb, "order_trace", true)?;
    build_order_fn(&mut mb, "order_hash", false)?;
    mb.finish()
}

#[test]
fn helper_operands_run_once_in_order_and_only_where_evaluated() {
    let m = build_order_module().unwrap();
    let want: Vec<String> = ORDER_KS
        .iter()
        .map(|&k| {
            let (t, h) = ref_order(k);
            format!("order {t:016x} {h:016x}")
        })
        .collect();

    for (label, module) in [("raw", m.clone()), ("opt", optimize(&m))] {
        let it = Interp::new(&module).expect("interp");
        let got: Vec<String> = ORDER_KS
            .iter()
            .map(|&k| {
                let arg = || [Value::int(Int::U64, i128::from(k))];
                let t = call_u64(&it, "order_trace", &mut arg());
                let h = call_u64(&it, "order_hash", &mut arg());
                format!("order {t:016x} {h:016x}")
            })
            .collect();
        assert_eq!(
            got, want,
            "{label} interp disagreed with the native reference"
        );
    }

    let dir = scratch("direct-order");
    let src = format!(
        r#"#![allow(dead_code, unused_variables, unused_assignments, unreachable_code, unused_comparisons)]
mod m {{
{code}
}}
fn main() {{
    for &k in &{ks:?} {{ println!("order {{:016x}} {{:016x}}", m::order_trace(k), m::order_hash(k)); }}
}}
"#,
        code = rust_source(&m),
        ks = ORDER_KS
    );
    let rs = dir.join("order.rs");
    std::fs::write(&rs, src).unwrap();
    let out = compile_and_run_rust(&rs, &dir.join("order"));
    let lines: Vec<String> = out.lines().map(|l| l.trim().to_string()).collect();
    assert_eq!(lines, want, "rust_emit disagreed with the native reference");

    #[cfg(unix)]
    {
        let code = emit(&harness::gpu(&m), Dialect::Cuda).expect("emit CUDA C++");
        let host = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/host");
        let mut cpp = format!(
            "#include <cstdio>\n#include <cstdint>\n{}#include \"{}\"\n{code}\nint main() {{\n",
            program_head(1, Dialect::Cuda),
            host.join("cuda_prelude.h").display()
        );
        for k in ORDER_KS {
            cpp.push_str(&format!(
                "    printf(\"order %016llx %016llx\\n\", (unsigned long long)m_order_trace({k}ull), (unsigned long long)m_order_hash({k}ull));\n"
            ));
        }
        cpp.push_str("    return 0;\n}\n");
        let lines = harness::compile_and_run_cpp(&dir, "order", &cpp);
        assert_eq!(lines, want, "CUDA C++ disagreed with the native reference");
    }
    let _ = std::fs::remove_dir_all(&dir);
}

// ---------------------------------------------------------------------------
// Refusals
// ---------------------------------------------------------------------------

/// Runs `f` as the body of a fresh unit function and gives its error
fn refused<F>(f: F) -> BuildError
where
    F: FnOnce(&mut BlockBuilder<'_, '_>, &StagedLocal, &StagedLocal) -> BuildResult<()>,
{
    let mut mb = ModuleBuilder::new(CheckCoverage::UNPRUNED);
    mb.func("probe", Ty::Unit, false, |fb| {
        let s = fb.param("s", words_ty(12), Pass::RefMut)?;
        let k = fb.param("k", Ty::Int(Int::U32), Pass::Value)?;
        let mut b = fb.body();
        f(&mut b, &s, &k)
    })
    .expect_err("the builder accepted a malformed construct")
}

#[test]
fn builder_refuses_bad_literals_layouts_and_control_flow() {
    // literal checks
    assert_eq!(
        refused(|_, s, _| s.get().index(u64v(12)).map(drop)),
        BuildError::IndexOutOfBounds { index: 12, len: 12 }
    );
    assert_eq!(
        refused(|_, s, _| s.place().index(u64v(40)).map(drop)),
        BuildError::IndexOutOfBounds { index: 40, len: 12 }
    );
    assert!(matches!(
        refused(|_, _, k| k.get().div_trunc(u32v(0)).map(drop)),
        BuildError::DivisionByZero(_)
    ));
    assert!(matches!(
        refused(|_, _, k| k.get().rem_trunc(u32v(0)).map(drop)),
        BuildError::DivisionByZero(_)
    ));
    assert_eq!(
        refused(|_, _, k| k.get().shift_left(u32v(32)).map(drop)),
        BuildError::ShiftOutOfRange {
            amount: 32,
            bits: 32
        }
    );
    assert_eq!(
        refused(|_, _, k| k.get().shift_right(StagedVal::i32(-1)).map(drop)),
        BuildError::ShiftOutOfRange {
            amount: -1,
            bits: 32
        }
    );

    // packed leaves and carriers
    assert!(matches!(
        Leaf::new(12, 12, 0, 4),
        Err(BuildError::InvalidLayout(_))
    ));
    assert!(matches!(
        Leaf::new(12, 0, 61, 4),
        Err(BuildError::InvalidLayout(_))
    ));
    assert!(matches!(
        Leaf::new(12, 0, 0, 0),
        Err(BuildError::InvalidLayout(_))
    ));
    assert!(matches!(
        Leaf::new(12, 0, u32::MAX, 2),
        Err(BuildError::InvalidLayout(_))
    ));
    assert!(matches!(Carrier::new(0), Err(BuildError::InvalidLayout(_))));
    let leaf18 = Leaf::new(18, 17, 0, 8).unwrap();
    assert!(matches!(
        refused(|_, s, _| state::read(s.get(), leaf18).map(drop)),
        BuildError::TypeMismatch { .. }
    ));
    let a = Leaf::new(12, 4, 0, 8).unwrap();
    let b = Leaf::new(12, 4, 7, 2).unwrap();
    assert!(matches!(
        refused(|bb, _, _| state::pack(bb, 12, vec![(a, u64v(1)), (b, u64v(1))]).map(drop)),
        BuildError::InvalidLayout(_)
    ));
    assert!(matches!(
        refused(|bb, _, _| state::pack(bb, 18, vec![(a, u64v(1))]).map(drop)),
        BuildError::InvalidLayout(_)
    ));
    // word counts past the widest state the ABI supports are refused, not allocated
    let max = u64::from(warpspec_lir::build::words::MAX_WORDS);
    for words in [0, max + 1, u64::MAX] {
        assert!(matches!(
            refused(|bb, _, _| state::pack(bb, words, vec![]).map(drop)),
            BuildError::InvalidLayout(_)
        ));
        assert!(matches!(
            Leaf::new(words, 0, 0, 1),
            Err(BuildError::InvalidLayout(_))
        ));
    }
    assert_eq!(Leaf::new(max, max - 1, 0, 1).unwrap().state_words(), max);
    assert!(matches!(
        Carrier::new(warpspec_lir::build::words::MAX_WORDS + 1),
        Err(BuildError::InvalidLayout(_))
    ));
    assert_eq!(Carrier::new(512).unwrap().room(), 64 * 512);
    assert!(matches!(
        refused(|b, s, _| {
            let c = Carrier::new(12)?;
            c.field(b, s.get(), 64 * 12 - 4, 8).map(drop)
        }),
        BuildError::InvalidLayout(_)
    ));
    assert!(matches!(
        refused(|b, s, _| {
            let c = Carrier::new(12)?;
            c.shl(b, s.get(), 64 * 12).map(drop)
        }),
        BuildError::ShiftOutOfRange { .. }
    ));
    assert!(matches!(
        refused(|b, s, _| {
            let c = Carrier::new(3)?;
            c.not(b, s.get()).map(drop)
        }),
        BuildError::TypeMismatch { .. }
    ));
    let leaf = Leaf::new(12, 2, 0, 8).unwrap();
    assert!(matches!(
        refused(|b, s, k| {
            // packed writes refuse calls in destination indices
            let idx = StagedVal::arena(ArenaFn::VecNew, vec![])?;
            let _ = k;
            let shared = b.let_val("arr", StagedVal::fill(StagedVal::fill(u64v(0), 12), 2))?;
            let _ = s;
            state::write(
                b,
                shared.place().index(idx.bit_and(u64v(1))?)?,
                leaf,
                u64v(1),
            )
        }),
        BuildError::InvalidLayout(_)
    ));

    // value-producing control flow
    assert!(matches!(
        refused(|b, _, k| {
            b.switch_val(u64_ty(), k.get(), |sw| {
                sw.arm(&[0], |_| Ok(u64v(1)))?;
                sw.default(|_| Ok(u32v(2)))
            })
            .map(drop)
        }),
        BuildError::TypeMismatch { .. }
    ));
    assert!(matches!(
        refused(|b, _, k| {
            b.switch_val(u64_ty(), k.get(), |sw| sw.arm(&[0], |_| Ok(u64v(1))))
                .map(drop)
        }),
        BuildError::InvalidSwitch(_)
    ));
    assert!(matches!(
        refused(|b, _, k| {
            b.if_val(
                u64_ty(),
                k.get().eq(u32v(0))?,
                |_| Ok(u64v(1)),
                |_| Ok(u32v(1)),
            )
            .map(drop)
        }),
        BuildError::TypeMismatch { .. }
    ));
    assert!(matches!(
        refused(|b, _, k| {
            b.if_val(u64_ty(), k.get(), |_| Ok(u64v(1)), |_| Ok(u64v(1)))
                .map(drop)
        }),
        BuildError::TypeMismatch { .. }
    ));
    // an arm of a fall-through switch cannot return past its label
    assert!(matches!(
        refused(|b, _, k| {
            b.switch_unit(k.get(), |sw| {
                sw.arm(&[0], |a| a.ret_unit())?;
                sw.default(|_| Ok(()))
            })
        }),
        BuildError::ControlFlowCrossing(_)
    ));
    // nor break out of a loop around it
    assert!(matches!(
        refused(|b, _, k| {
            b.infinite_loop(|lb| {
                lb.switch_unit(k.get(), |sw| {
                    sw.arm(&[0], |a| a.break_loop())?;
                    sw.default(|_| Ok(()))
                })?;
                lb.break_loop()
            })
        }),
        BuildError::ControlFlowCrossing(_)
    ));
    // a value loop left by a bare break would reach its end without a value
    assert!(matches!(
        refused(|b, _, _| { b.loop_val(u64_ty(), |lb, _| lb.break_loop()).map(drop) }),
        BuildError::ControlFlowCrossing(_)
    ));
    assert!(matches!(
        refused(|b, _, k| b.guard(k.get().eq(u32v(0))?, |_| Ok(()))),
        BuildError::ControlFlowCrossing(_)
    ));
    assert!(matches!(
        refused(|b, _, k| b.guard(k.get(), |g| g.ret_unit())),
        BuildError::TypeMismatch { .. }
    ));
    assert!(matches!(
        refused(|b, _, k| b.unwrap_ok("r", k.get(), |g| g.ret_unit()).map(drop)),
        BuildError::TypeMismatch { .. }
    ));
    assert_eq!(
        refused(|b, _, k| b.matches(k.get(), &[CasePat::Eq(-1)]).map(drop)),
        BuildError::IntOutOfRange {
            ty: Int::U32,
            value: -1
        }
    );
    // ranges that hold no value, which rustc refuses in a pattern too
    for (lo, hi) in [
        (Bound::Included(5), Bound::Excluded(5)),
        (Bound::Included(5), Bound::Included(4)),
        (Bound::Excluded(4), Bound::Included(4)),
        (Bound::Unbounded, Bound::Excluded(0)),
        (Bound::Excluded(i128::from(u32::MAX)), Bound::Unbounded),
    ] {
        assert!(matches!(
            refused(|b, _, k| b.matches(k.get(), &[CasePat::Range(lo, hi)]).map(drop)),
            BuildError::InvalidSwitch(_)
        ));
    }
    // `u128::MAX..=5` holds nothing, though -1 < 5 as an i128
    assert!(matches!(
        refused(|b, _, k| {
            let range = CasePat::Range(Bound::Included(-1), Bound::Included(5));
            b.matches(k.get().cast(Int::U128)?, &[range]).map(drop)
        }),
        BuildError::InvalidSwitch(_)
    ));
    let mut mb = ModuleBuilder::new(CheckCoverage::UNPRUNED);
    mb.func("wide_open", Ty::Bool, false, |fb| {
        let x = fb.param("x", Ty::Int(Int::U128), Pass::Value)?;
        let mut b = fb.body();
        // u128 values lie past i128::MAX, so this range is not empty
        let open = CasePat::Range(Bound::Excluded(i128::MAX), Bound::Unbounded);
        // `5..=u128::MAX`, whose top literal holds u128::MAX's bits
        let to_max = CasePat::Range(Bound::Included(5), Bound::Included(-1));
        let hit = b.matches(x.get(), &[open, to_max])?;
        b.ret(hit)
    })
    .unwrap();
    assert!(matches!(
        refused(|b, _, k| { b.for_range_val("i", k.get(), u64v(3), |_, _| Ok(())) }),
        BuildError::TypeMismatch { .. }
    ));
    // a fallible arena call unwraps to its handle once its flag is checked
    let mut mb = ModuleBuilder::new(CheckCoverage::UNPRUNED);
    mb.func("arena_int", Ty::Int(Int::U32), false, |fb| {
        let v = fb.param("v", Ty::Int(Int::I64), Pass::Value)?;
        let mut b = fb.body();
        let r = StagedVal::arena(ArenaFn::Int, vec![v.get()])?;
        let h = b.unwrap_ok("h", r, |f| f.ret(u32v(u32::MAX)))?;
        assert_eq!(h.ty(), &Ty::Int(Int::U32));
        b.ret(h)
    })
    .unwrap();
    mb.finish().unwrap();
}

#[test]
fn packed_writes_tuple_guards_and_masks_agree_across_backends() -> BuildResult<()> {
    fn append_one(
        b: &BlockBuilder<'_, '_>,
        target: StagedArg,
        result: u64,
    ) -> BuildResult<StagedVal> {
        b.call(
            "change",
            vec![
                target,
                StagedArg::value(u64v(1)),
                StagedArg::value(u64v(result)),
            ],
        )
    }
    let mut mb = function_module()?;
    traced_identity(&mut mb, "change", u64_ty())?;
    mb.func("write_index", u64_ty(), false, |fb| {
        let mut b = fb.body();
        let i = b.let_val("i", u64v(0))?;
        let states = b.let_val(
            "states",
            StagedVal::array(
                words_ty(1),
                vec![
                    StagedVal::fill(u64v(0xab00), 1),
                    StagedVal::fill(u64v(0xcd00), 1),
                ],
            )?,
        )?;
        let raw = append_one(&b, StagedArg::local_ref(&i), 42)?;
        state::write(
            &mut b,
            states.place().index(i.get())?,
            Leaf::new(1, 0, 0, 8)?,
            raw,
        )?;
        let word = |n| states.get().index(u64v(n))?.index(u64v(0));
        b.ret(
            i.get()
                .shift_left(u32v(32))?
                .bit_or(word(0)?.shift_left(u32v(16))?)?
                .bit_or(word(1)?)?,
        )
    })?;
    mb.func("checked_tuple", u64_ty(), false, |fb| {
        let mut b = fb.body();
        let pair = |v, ok| StagedVal::tuple(vec![u64v(v), StagedVal::bool(ok)]);
        let input = b.let_val("input", pair(7, true))?;
        let result = b.unwrap_ok("checked", input.get(), |f| f.ret(u64v(0)))?;
        b.assign(input.place(), pair(99, false))?;
        b.ret(result)
    })?;
    mb.func("shared_word", u64_ty(), false, |fb| {
        let mut b = fb.body();
        let x = b.let_val("x", u64v(7))?;
        let later = append_one(&b, StagedArg::local_ref(&x), 42)?;
        let packed = state::pack(
            &mut b,
            1,
            vec![
                (Leaf::new(1, 0, 0, 8)?, x.get()),
                (Leaf::new(1, 0, 8, 8)?, later),
            ],
        )?;
        let word = b.let_val("word", packed.index(u64v(0))?)?;
        b.ret(x.get().shift_left(u32v(16))?.bit_or(word.get())?)
    })?;
    mb.func("scalar_order", u64_ty(), false, |fb| {
        let mut b = fb.body();
        let x = b.let_val("x", u64v(7))?;
        let change = append_one(&b, StagedArg::local_ref(&x), 3)?;
        let c = Carrier::new(1)?;
        let and = c.and(&mut b, x.get(), change.clone())?;
        let first = b.let_val("first", and)?;
        let field = c.field_dyn(&mut b, x.get(), change.cast(Int::U32)?, 8)?;
        b.ret(first.get().shift_left(u32v(8))?.bit_or(field)?)
    })?;
    mb.func("other_word", u64_ty(), false, |fb| {
        let mut b = fb.body();
        let s = b.let_val(
            "s",
            StagedVal::array(u64_ty(), vec![u64v(0xab00), u64v(2)])?,
        )?;
        let change = append_one(&b, StagedArg::place(s.place().index(u64v(1))?), 42)?;
        state::write(&mut b, s.place(), Leaf::new(2, 0, 0, 8)?, change)?;
        b.ret(
            s.get()
                .index(u64v(0))?
                .shift_left(u32v(8))?
                .bit_or(s.get().index(u64v(1))?)?,
        )
    })?;
    mb.func("empty_fields", u64_ty(), false, |fb| {
        let mut b = fb.body();
        let x = b.let_val("x", u64v(0))?;
        let change = append_one(&b, StagedArg::local_ref(&x), 15)?;
        let c = Carrier::new(1)?;
        let fixed = c.field(&mut b, change.clone(), 64, 0)?;
        let a = b.let_val("a", fixed)?;
        let dynamic = c.field_dyn(&mut b, change.clone(), change.cast(Int::U32)?, 0)?;
        let d = b.let_val("d", dynamic)?;
        b.ret(
            x.get()
                .shift_left(u32v(8))?
                .bit_or(a.get())?
                .bit_or(d.get())?,
        )
    })?;
    mb.func("retry", u64_ty(), false, |fb| {
        let mut b = fb.body();
        let x = b.let_val("x", u64v(0))?;
        let change = append_one(&b, StagedArg::local_ref(&x), 7)?;
        let tuple = StagedVal::tuple(vec![change.clone(), StagedVal::bool(true)]);
        assert!(matches!(
            b.unwrap_ok("bad", tuple.clone(), |_| Ok(())),
            Err(BuildError::ControlFlowCrossing(_))
        ));
        assert!(matches!(
            b.for_range_val("i", change.clone(), change, |_, _| Err(
                BuildError::InvalidLayout("bad body".into())
            )),
            Err(BuildError::InvalidLayout(_))
        ));
        let value = b.unwrap_ok("good", tuple, |f| f.ret(u64v(0)))?;
        b.ret(x.get().shift_left(u32v(8))?.bit_or(value)?)
    })?;
    mb.func("many_patterns", u64_ty(), false, |fb| {
        let mut b = fb.body();
        let x = b.let_val("x", u64v(299))?;
        let patterns = (0..300).map(CasePat::Eq).collect::<Vec<_>>();
        let hit = b.matches(x.get(), &patterns)?;
        b.ret(hit.cast(Int::U64)?)
    })?;
    let mut cases = vec![
        ("scalar_order", 0x030e),
        ("other_word", 0xab_2a21),
        ("empty_fields", 0x0001_1100),
        ("retry", 0x0107),
        ("many_patterns", 1),
        ("write_index", 0x0001_ab2a_cd00u64),
        ("checked_tuple", 7),
        ("shared_word", 0x71_2a07),
    ];
    for (name, n, width) in [
        ("mask_one", 1, 64),
        ("mask_two", 2, 128),
        ("mask_three", 3, 192),
        ("mask_past", 4, u32::MAX),
    ] {
        mb.func(name, u64_ty(), false, |fb| {
            let mut b = fb.body();
            let c = Carrier::new(n)?;
            let mask = c.mask_dyn(&mut b, u32v(width))?;
            let mut words = carrier_words(c, &mask)?.into_iter();
            let first = words.next().unwrap();
            b.ret(words.try_fold(first, StagedVal::bit_and)?)
        })?;
        cases.push((name, u64::MAX));
    }
    let m = mb.finish()?;
    let dir = scratch("direct-snapshots");
    let mut rust = format!(
        "#![allow(unused, unreachable_code)]\nmod m {{ {} }}\nfn main() {{\n",
        rust_source(&m)
    );
    let mut cpp = String::from("int main() {\n");
    let mut want = Vec::new();
    let opt = optimize(&m);
    for (name, expected) in cases {
        for module in [&m, &opt] {
            assert_eq!(
                call_u64(&Interp::new(module).unwrap(), name, &mut []),
                expected,
                "{name}"
            );
        }
        rust.push_str(&format!("println!(\"{{}}\",m::{name}());\n"));
        cpp.push_str(&format!(
            "printf(\"%llu\\n\",(unsigned long long)m_{name}(TRAP));\n"
        ));
        want.push(expected.to_string());
    }
    let rs = dir.join("snapshots.rs");
    std::fs::write(&rs, format!("{rust}}}")).unwrap();
    assert_eq!(
        compile_and_run_rust(&rs, &dir.join("snapshots"))
            .lines()
            .collect::<Vec<_>>(),
        want
    );
    #[cfg(unix)]
    for (dialect, tag) in [(Dialect::Cuda, "cuda"), (Dialect::Msl, "msl")] {
        // MSL's functions take the flag a failed check sets
        let trap = match dialect {
            Dialect::Msl => "static uint ws_trap = 0u;\n#define TRAP ws_trap\n",
            Dialect::Cuda => "#define TRAP\n",
        };
        let head = harness::host_source(&m, dialect);
        let src = format!("{head}\n{trap}{cpp}return TRAP + 0;\n}}");
        assert_eq!(harness::compile_and_run_cpp(&dir, tag, &src), want, "{tag}");
    }
    let _ = std::fs::remove_dir_all(dir);
    Ok(())
}
