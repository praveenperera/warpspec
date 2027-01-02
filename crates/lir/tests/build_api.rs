//! Direct model builder tests:
//!
//! 1. Builds a complete TLA+-style model (constants, static tables, ABI constants, `enabled`,
//!    `build`, `successors`, `invariants_hold`, `fingerprint`, `live_state`, `live_step`, and
//!    `ModelMeta`) directly via `ModuleBuilder` and verifies identical execution across
//!    `lir::interp`, `opt::optimize` + `lir::interp`, `lir::c` (MSL & CUDA), and compiled
//!    `rust_emit` (`rustc --edition 2024 -D warnings -C overflow-checks=on`).
//! 2. Exercises every typed operator, intrinsic, control-flow construct (`for_range`,
//!    `while_loop`, `infinite_loop`, `labeled`, `expr_block`, `switch` with reordered default
//!    and without default, `let_ref`, `Pass::Ref`/`RefMut`), and `warpspec_abi` packing helper
//!    across `interp`, `c`, and `rust_emit`.
//! 3. Verifies every `BuildError` validation guard rejects ill-typed or malformed IR at
//!    construction time.

use std::collections::{BTreeMap, HashSet};
use std::path::Path;
use std::process::Command;

use warpspec_lir::build::{BuildError, ModuleBuilder, StagedArg, StagedVal, TypedVal, abi};
use warpspec_lir::interp::{self, Interp, Value};
use warpspec_lir::ir::{ConstVal, Int, Intrinsic, Liveness, Pass, SinkProtocol, Table, Ty};
use warpspec_lir::opt::optimize;
use warpspec_lir::{CheckCoverage, MissingChecks, PrunedChecks, PrunedCodes};
use warpspec_lir::{
    Dialect, GpuModule, RustOptions, VerifyError, emit, emit_rust_with, verify, verify_probe,
};

#[path = "support/build_harness.rs"]
mod harness;

#[cfg(unix)]
use harness::run_c_host_bfs;
use harness::{compile_and_run_rust, scratch};

/// Builds a 1-word counter/ring state machine directly via `ModuleBuilder`:
/// - State `x` in `0..8`, initial state `x = 0`
/// - Slot 0: enabled when `x < 7`, sets `t[0] = (x + 1) % 8` (via `NEXT_TABLE`)
/// - Slot 1: enabled when `x >= 4`, resets `t[0] = 0` (when `x == 7` emits 2 copies via `pack_build`)
/// - Invariant `InBounds`: `x < 8` (always holds)
/// - Liveness: state atom 0 (`x == 7`), step atom 0 (`t[0] < s[0]`, wrap-around step)
fn build_counter_model() -> (warpspec_lir::ir::Module, warpspec_lir::ModelMeta) {
    let state_ty = Ty::Array(Box::new(Ty::Int(Int::U64)), 1);
    let mask_ty = Ty::Array(Box::new(Ty::Int(Int::U64)), 1);

    let mut mb = ModuleBuilder::new(CheckCoverage::UNPRUNED);
    mb.set_init(1, vec![0], 1)
        .set_check_deadlock(true)
        .set_invariants(vec!["InBounds".into()], true);
    mb.add_u64_const("W", 1).unwrap();
    mb.meta_mut().tlc_action_ids = vec![0, 1];
    mb.add_u64_const("SLOTS", 2).unwrap();
    mb.add_u64_const("MASK_WORDS", 1).unwrap();
    mb.add_bool_const("CHECK_DEADLOCK", true).unwrap();
    mb.add_u64_table("NEXT_TABLE", &[1, 2, 3, 4, 5, 6, 7, 0])
        .unwrap();
    mb.add_abi_model_consts().unwrap();

    // Forward-declare `fmix` so `fingerprint` can call it before definition.
    mb.declare_func(
        "fmix",
        vec![(Pass::Value, Ty::Int(Int::U64))],
        Ty::Int(Int::U64),
        false,
    )
    .unwrap();

    // enabled(s: &State) -> [u64; 1]
    mb.func("enabled", mask_ty.clone(), false, |fb| {
        let s = fb.param("s", state_ty.clone(), Pass::Ref)?;
        let mut b = fb.body();
        let x = TypedVal::<u64>::from_val(s.get().index(StagedVal::u64(0))?)?;
        let s0 = x.clone().lt(TypedVal::lit(7u64)).cast::<u64>();
        let s1 = x.ge(TypedVal::lit(4u64)).cast::<u64>() << TypedVal::lit(1u32);
        let mask = StagedVal::array(Ty::Int(Int::U64), vec![(s0 | s1).into_val()])?;
        b.ret(mask)
    })
    .unwrap();

    // build(s: &State, t: &mut State, k: u32) -> u32
    mb.func("build", Ty::Int(Int::U32), false, |fb| {
        let s = fb.param("s", state_ty.clone(), Pass::Ref)?;
        let t = fb.param("t", state_ty.clone(), Pass::RefMut)?;
        let k = fb.param_typed::<u32>("k", Pass::Value)?;
        let mut b = fb.body();
        let x = TypedVal::<u64>::from_val(s.get().index(StagedVal::u64(0))?)?;
        let res = b.expr_block(Ty::Int(Int::U32), |eb, lbl| {
            eb.switch(k.get(), |sw| {
                sw.arm(&[0], |a| {
                    let lut = a.const_val("NEXT_TABLE")?;
                    let next_x = lut.index(x.clone().into_val())?;
                    a.assign(t.place().index(StagedVal::u64(0))?, next_x)?;
                    let packed = abi::pack_build(
                        a,
                        TypedVal::lit(warpspec_abi::BUILT),
                        TypedVal::lit(1u32),
                    )?;
                    a.exit_val(lbl, packed)
                })?;
                sw.arm(&[1], |a| {
                    a.assign(t.place().index(StagedVal::u64(0))?, StagedVal::u64(0))?;
                    let copies = x
                        .clone()
                        .eq(TypedVal::lit(7u64))
                        .select(TypedVal::lit(2u32), TypedVal::lit(1u32));
                    let packed = abi::pack_build(a, TypedVal::lit(warpspec_abi::BUILT), copies)?;
                    a.exit_val(lbl, packed)
                })?;
                sw.default(|a| a.exit_val(lbl, TypedVal::lit(warpspec_abi::OVERFLOW)))
            })
        })?;
        b.ret(res)
    })
    .unwrap();

    // successors<S: Sink>(s: &State, sink: &mut S) -> u32
    mb.func("successors", Ty::Int(Int::U32), true, |fb| {
        let s = fb.param("s", state_ty.clone(), Pass::Ref)?;
        let mut b = fb.body();
        let m = b.let_val("m", b.call("enabled", vec![StagedArg::local_ref(&s)])?)?;
        let n = b.let_typed::<u32>("n", TypedVal::lit(0u32))?;
        let bits = b.let_typed::<u64>(
            "bits",
            TypedVal::<u64>::from_val(m.get().index(StagedVal::u64(0))?)?,
        )?;
        b.while_loop(bits.get().ne(TypedVal::lit(0u64)), |wb| {
            let k = wb.let_typed::<u32>("k", bits.get().trailing_zeros())?;
            wb.assign_typed(&bits, bits.get() & (bits.get() - TypedVal::lit(1u64)))?;
            let t = wb.let_val("t", s.get())?;
            let r_val = wb.call(
                "build",
                vec![
                    StagedArg::local_ref(&s),
                    StagedArg::local_ref(&t),
                    StagedArg::value(k.get()),
                ],
            )?;
            let r = wb.let_typed::<u32>("r", TypedVal::from_val(r_val)?)?;
            let out = abi::build_outcome(r.get());
            let raw_c = abi::build_raw_count(r.get());
            let fork_ovf = abi::is_fork_overflow(wb, r.get())?;
            let copies = fork_ovf.clone().select(TypedVal::lit(1u32), raw_c);
            wb.if_then(
                out.clone().ne(TypedVal::lit(warpspec_abi::DISABLED)),
                |ib| {
                    let sum = abi::saturating_add_u32(ib, n.get(), copies.clone())?;
                    ib.assign_typed(&n, sum)?;
                    ib.for_range("c", TypedVal::lit(0u32), copies.clone(), |fb_c, _| {
                        fb_c.sink_generated()?;
                        fb_c.if_then(out.clone().eq(TypedVal::lit(warpspec_abi::BUILT)), |eb| {
                            eb.sink_emit(t.get())
                        })
                    })
                },
            )?;
            wb.if_then(
                out.eq(TypedVal::lit(warpspec_abi::OVERFLOW)).or(fork_ovf),
                |ob| ob.sink_overflow(),
            )
        })?;
        b.ret(n.get())
    })
    .unwrap();

    // invariants_hold(s: &State) -> u32
    mb.func("invariants_hold", Ty::Int(Int::U32), false, |fb| {
        let s = fb.param("s", state_ty.clone(), Pass::Ref)?;
        let mut b = fb.body();
        let x = TypedVal::<u64>::from_val(s.get().index(StagedVal::u64(0))?)?;
        b.if_then(x.ge(TypedVal::lit(8u64)), |ib| ib.ret(TypedVal::lit(1u32)))?;
        b.ret(TypedVal::lit(0u32))
    })
    .unwrap();

    // fingerprint(s: &State) -> u64
    mb.func("fingerprint", Ty::Int(Int::U64), false, |fb| {
        let s = fb.param("s", state_ty.clone(), Pass::Ref)?;
        let mut b = fb.body();
        let x = TypedVal::<u64>::from_val(s.get().index(StagedVal::u64(0))?)?;
        let mixed = b.call(
            "fmix",
            vec![StagedArg::value(
                x ^ TypedVal::lit(0x9e37_79b9_7f4a_7c15u64),
            )],
        )?;
        b.ret(mixed)
    })
    .unwrap();

    // Define the forward-declared `fmix` helper.
    mb.func("fmix", Ty::Int(Int::U64), false, |fb| {
        let x = fb.param_typed::<u64>("x", Pass::Value)?;
        let mut b = fb.body();
        b.assign_typed(&x, x.get() ^ (x.get() >> TypedVal::lit(30u32)))?;
        b.assign_typed(&x, x.get() * TypedVal::lit(0xbf58_476d_1ce4_e5b9u64))?;
        b.assign_typed(&x, x.get() ^ (x.get() >> TypedVal::lit(27u32)))?;
        b.assign_typed(&x, x.get() * TypedVal::lit(0x94d0_49bb_1331_11ebu64))?;
        b.ret(x.get() ^ (x.get() >> TypedVal::lit(31u32)))
    })
    .unwrap();

    // Liveness module with 1 state atom and 1 step atom.
    let mut tables = BTreeMap::new();
    tables.insert(
        "atom_names".into(),
        Table::List(vec![Table::Str("x = 7".into()), Table::Str("wrap".into())]),
    );
    tables.insert("fair".into(), Table::List(vec![]));
    tables.insert("init".into(), Table::List(vec![]));
    tables.insert("action".into(), Table::List(vec![]));
    tables.insert("checks".into(), Table::List(vec![]));
    tables.insert("solutions".into(), Table::List(vec![]));
    mb.build_live(1, 1, tables, |lb| {
        let bits_ty = Ty::Array(Box::new(Ty::Int(Int::U64)), 1);
        lb.func("live_state", Ty::Int(Int::U32), |fb| {
            let s = fb.param("s", state_ty.clone(), Pass::Ref)?;
            let _init = fb.param_typed::<bool>("init", Pass::Value)?;
            let out = fb.param("out", bits_ty.clone(), Pass::RefMut)?;
            let mut b = fb.body();
            let x = TypedVal::<u64>::from_val(s.get().index(StagedVal::u64(0))?)?;
            b.if_then(x.eq(TypedVal::lit(7u64)), |ib| {
                let cur = TypedVal::<u64>::from_val(out.get().index(StagedVal::u64(0))?)?;
                ib.assign(
                    out.place().index(StagedVal::u64(0))?,
                    cur | TypedVal::lit(1u64),
                )
            })?;
            b.ret(TypedVal::lit(0u32))
        })?;
        lb.func("live_step", Ty::Int(Int::U32), |fb| {
            let s = fb.param("s", state_ty.clone(), Pass::Ref)?;
            let t = fb.param("t", state_ty.clone(), Pass::Ref)?;
            let _real = fb.param_typed::<bool>("real", Pass::Value)?;
            let out = fb.param("out", bits_ty, Pass::RefMut)?;
            let mut b = fb.body();
            let sx = TypedVal::<u64>::from_val(s.get().index(StagedVal::u64(0))?)?;
            let tx = TypedVal::<u64>::from_val(t.get().index(StagedVal::u64(0))?)?;
            b.if_then(tx.lt(sx), |ib| {
                let cur = TypedVal::<u64>::from_val(out.get().index(StagedVal::u64(0))?)?;
                ib.assign(
                    out.place().index(StagedVal::u64(0))?,
                    cur | TypedVal::lit(1u64),
                )
            })?;
            b.ret(TypedVal::lit(0u32))
        })
    })
    .unwrap();

    // the raw module, as the optimizer and the emitters' harness take it
    let (m, meta) = mb.finish_with_meta("direct_counter").unwrap();
    (m.into_module(), meta)
}

#[test]
fn direct_built_model_matches_across_interp_c_and_rust_emit() {
    let (m, meta) = build_counter_model();
    assert_eq!(meta.name, "direct_counter");
    assert_eq!(meta.words, 1);
    assert_eq!(meta.init, vec![0]);
    assert_eq!(meta.init_generated, 1);
    assert!(meta.check_deadlock);
    assert!(meta.inv_one_code);
    assert!(meta.live());

    // Expected counts for this ring:
    // States: 0..=7 (8 distinct states)
    // Generated: 1 (init)
    //   x=0..3: 1 succ each = 4
    //   x=4..6: 2 succ each (x+1 and 0) = 6
    //   x=7: 2 copies of 0 = 2
    //   Total generated = 1 + 4 + 6 + 2 = 13, depth = 8.
    let expected_counts = (8u64, 13u64, 8u64);

    // 1. Run BFS via `lir::interp` on raw IR and optimized IR.
    for (label, module) in [("raw", m.clone()), ("opt", optimize(&m))] {
        let it = Interp::new(&module).expect("interp");
        let state = |x: u64| Value::Array(vec![Value::Int(Int::U64, i128::from(x))]);

        #[derive(Default)]
        struct Col {
            out: Vec<u64>,
            generated: u64,
            overflow: bool,
        }
        impl interp::Sink for Col {
            fn generated(&mut self) {
                self.generated += 1;
            }
            fn overflow(&mut self) {
                self.overflow = true;
            }
            fn emit(&mut self, v: Value) {
                if let Value::Array(ws) = v {
                    self.out.push(ws[0].bits().unwrap() as u64);
                }
            }
            fn pruned(&mut self, _: u32) {}
        }

        let mut seen = HashSet::new();
        let mut cur = vec![0u64];
        seen.insert(
            it.call("fingerprint", &mut [state(0)], None)
                .unwrap()
                .bits()
                .unwrap() as u64,
        );
        let (mut generated, mut depth) = (1u64, 1u64);
        while !cur.is_empty() {
            let mut next = Vec::new();
            for s in cur {
                assert_eq!(
                    it.call("invariants_hold", &mut [state(s)], None)
                        .unwrap()
                        .bits(),
                    Some(0)
                );
                let mut col = Col::default();
                it.call("successors", &mut [state(s)], Some(&mut col))
                    .unwrap();
                assert!(!col.overflow);
                generated += col.generated;
                for t in col.out {
                    let fp = it
                        .call("fingerprint", &mut [state(t)], None)
                        .unwrap()
                        .bits()
                        .unwrap() as u64;
                    if seen.insert(fp) {
                        next.push(t);
                    }
                }
            }
            if !next.is_empty() {
                depth += 1;
            }
            cur = next;
        }
        assert_eq!(
            (seen.len() as u64, generated, depth),
            expected_counts,
            "{label}"
        );

        // Check liveness atoms directly through Interp.
        let mut sb = [state(7), Value::Bool(false), state(0)];
        assert_eq!(
            it.call("live_state", &mut sb, None).unwrap().bits(),
            Some(0)
        );
        assert_eq!(sb[2], state(1), "{label}: x=7 sets state atom 0");

        let mut eb = [state(7), state(0), Value::Bool(true), state(0)];
        assert_eq!(it.call("live_step", &mut eb, None).unwrap().bits(), Some(0));
        assert_eq!(eb[3], state(1), "{label}: 7->0 sets step atom 0");

        // Check invariant failure on out-of-bounds state 8.
        assert_eq!(
            it.call("invariants_hold", &mut [state(8)], None)
                .unwrap()
                .bits(),
            Some(1),
            "{label}"
        );
    }

    // 2. Emit & run MSL + CUDA C++ via host C++ BFS driver (Unix).
    let dir = scratch("counter-model");
    #[cfg(unix)]
    {
        let want_json = format!(
            "{{\"distinct\":{},\"generated\":{},\"depth\":{},\"stop\":\"none\",\"code\":0}}",
            expected_counts.0, expected_counts.1, expected_counts.2
        );
        for d in [Dialect::Msl, Dialect::Cuda] {
            let line = run_c_host_bfs(&m, d, &dir, &format!("bfs-{d:?}"));
            assert_eq!(line, want_json, "{d:?}");
        }
    }

    // 3. Emit & compile Rust via `rust_emit` (`-D warnings -C overflow-checks=on`) and verify BFS + liveness.
    let emitted = emit_rust_with(
        &harness::probe(&m),
        &RustOptions {
            crate_attrs: false,
            emit_abi_helpers: true,
            ..RustOptions::default()
        },
    )
    .expect("emit_rust");
    assert!(emitted.features.sinks.contains(&SinkProtocol::Search));
    assert!(emitted.features.uses_live);

    let harness = format!(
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
    let mut sb = [0u64; 1];
    assert_eq!(m::live::state(&[7], false, &mut sb), 0);
    let mut eb = [0u64; 1];
    assert_eq!(m::live::step(&[7], &[0], true, &mut eb), 0);
    let bad_inv = m::invariants_hold(&[8]);
    let mut buf = [0u64; 1];
    unsafe {{ m::store(buf.as_mut_ptr(), &[42]); }}
    let loaded = unsafe {{ m::load(buf.as_ptr()) }};
    println!("{{}} {{}} {{}} {{}} {{}} {{}} {{}}", seen.len(), generated, depth, sb[0], eb[0], bad_inv, loaded[0]);
}}
"#,
        code = emitted.code
    );
    let rs_path = dir.join("counter.rs");
    let exe_path = dir.join("counter");
    std::fs::write(&rs_path, harness).unwrap();
    let stdout = compile_and_run_rust(&rs_path, &exe_path);
    assert_eq!(stdout.trim(), "8 13 8 1 1 1 42");
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn direct_built_typed_ops_control_flow_and_abi_match_across_backends() {
    let mut mb = ModuleBuilder::new(CheckCoverage::UNPRUNED);
    mb.set_init(1, vec![0], 1).set_check_deadlock(false);
    mb.add_u64_const("W", 1).unwrap();
    mb.add_bool_const("CHECK_DEADLOCK", false).unwrap();
    mb.add_u32_table("MIX_TAB", &[11, 22, 33, 44]).unwrap();

    // Helper taking &mut u32 to exercise Pass::RefMut + let_ref.
    mb.func("bump_ref", Ty::Unit, false, |fb| {
        let x = fb.param_typed::<u32>("x", Pass::RefMut)?;
        let delta = fb.param_typed::<u32>("delta", Pass::Value)?;
        let mut b = fb.body();
        let r = b.let_ref("r", x.place().into_staged(), true)?;
        let sum = r.get().wrapping_add(delta.get().into_val())?;
        b.assign_local(&r, sum)?;
        b.ret_unit()
    })
    .unwrap();

    // Rich arithmetic, bit ops, intrinsics, shifts, euclid, narrow wrapping, 128-bit.
    mb.func("arith_all", Ty::Int(Int::U64), false, |fb| {
        let a = fb.param_typed::<i64>("a", Pass::Value)?;
        let b_arg = fb.param_typed::<i64>("b", Pass::Value)?;
        let mut b = fb.body();
        // Safe nonzero divisor avoiding MIN / -1.
        let safe_d = b_arg
            .get()
            .eq(TypedVal::lit(0i64))
            .or(b_arg.get().eq(TypedVal::lit(-1i64)))
            .select(TypedVal::lit(3i64), b_arg.get());
        let d = b.let_typed("d", safe_d)?;

        let sum = a.get() + d.get();
        let diff = a.get() - d.get();
        let prod = a.get() * d.get();
        let q = a.get() / d.get();
        let r = a.get() % d.get();
        let eq = a.get().div_euclid(d.get());
        let er = a.get().rem_euclid(d.get());
        let mn = a.get().min(d.get());
        let mx = a.get().max(d.get());
        let ab = a.get().abs();
        let neg = -a.get();
        let sh = (a.get() << d.get()) ^ (a.get() >> d.get());
        let wsh = a.get().wrapping_shl(d.get().cast::<u32>())
            ^ a.get().wrapping_shr(d.get().cast::<u32>());
        let bits = (a.get().count_ones() + d.get().trailing_zeros() + a.get().leading_zeros())
            .cast::<i64>();
        let rev = a.get().reverse_bits();

        // Narrow i8 wrapping negation & 128-bit cast round-trip.
        let n8 = (-a.get().cast::<i8>()).cast::<i64>();
        let wide =
            ((a.get().cast::<u128>() * d.get().cast::<u128>()) >> TypedVal::lit(3u8)).cast::<u64>();

        let acc =
            (sum ^ diff ^ prod ^ q ^ r ^ eq ^ er ^ mn ^ mx ^ ab ^ neg ^ sh ^ wsh ^ bits ^ rev ^ n8)
                .cast::<u64>()
                ^ wide;
        b.ret(acc)
    })
    .unwrap();

    // Control flow: for_range with continue + break + u8::MAX boundary, labeled exit,
    // expr_block, switch with default BEFORE cases, let_ref, Pass::RefMut call.
    mb.func("control_all", Ty::Int(Int::U32), false, |fb| {
        let seed = fb.param_typed::<u32>("seed", Pass::Value)?;
        let mut b = fb.body();
        let acc = b.let_typed("acc", seed.get())?;

        // for_range over u8 up to u8::MAX (tests no wrap on last step + continue + break).
        b.for_range(
            "i",
            TypedVal::lit(250u8),
            TypedVal::lit(u8::MAX),
            |fb_i, i| {
                fb_i.if_then(i.clone().eq(TypedVal::lit(252u8)), |cb| cb.continue_loop())?;
                fb_i.call_stmt(
                    "bump_ref",
                    vec![
                        StagedArg::place(acc.place().into_staged()),
                        StagedArg::value(i.clone().cast::<u32>()),
                    ],
                )?;
                fb_i.if_then(i.eq(TypedVal::lit(254u8)), |bb| bb.break_loop())
            },
        )?;

        // Labeled statement block with early exit.
        b.labeled(|lb, lbl| {
            lb.if_then(
                acc.get()
                    .bit_and(TypedVal::lit(1u32))
                    .eq(TypedVal::lit(0u32)),
                |ib| {
                    ib.assign_typed(&acc, acc.get() + TypedVal::lit(100u32))?;
                    ib.exit_unit(lbl)
                },
            )?;
            lb.assign_typed(&acc, acc.get() + TypedVal::lit(7u32))
        })?;

        // Switch with default arm placed BEFORE specific case arms (must still match cases first!).
        let sw_val = b.expr_block(Ty::Int(Int::U32), |eb, lbl| {
            let rem = acc.get() % TypedVal::lit(4u32);
            eb.switch(rem, |sw| {
                sw.default(|a| a.exit_val(lbl, TypedVal::lit(99u32)))?;
                sw.arm(&[0, 2], |a| {
                    let tab = a.const_val("MIX_TAB")?;
                    let v = tab.index(StagedVal::u64(1))?;
                    a.exit_val(lbl, v)
                })?;
                sw.arm(&[1], |a| a.exit_val(lbl, TypedVal::lit(55u32)))
            })
        })?;

        // Fill + index + tuple place mutation.
        let arr = b.let_val("arr", StagedVal::fill(StagedVal::u32(5), 4))?;
        b.assign(arr.place().index(StagedVal::u64(2))?, sw_val)?;
        let tup = b.let_val(
            "tup",
            StagedVal::tuple(vec![
                acc.get().into_val(),
                arr.get().index(StagedVal::u64(2))?,
            ]),
        )?;
        b.assign(
            tup.place().field(0)?,
            acc.get().wrapping_add(TypedVal::lit(1u32)),
        )?;
        let out = tup.get().field(0)?.wrapping_add(tup.get().field(1)?)?;
        b.ret(out)
    })
    .unwrap();

    // ABI packing parity function.
    mb.func("abi_check", Ty::Int(Int::U64), false, |fb| {
        let outcome = fb.param_typed::<u32>("outcome", Pass::Value)?;
        let count = fb.param_typed::<u32>("count", Pass::Value)?;
        let a = fb.param_typed::<u32>("a", Pass::Value)?;
        let b_in = fb.param_typed::<u32>("b", Pass::Value)?;
        let mut b = fb.body();
        let packed = abi::pack_build(&mut b, outcome.get(), count.get())?;
        let sat = abi::saturating_add_u32(&mut b, a.get(), b_in.get())?;
        let fork = abi::is_fork_overflow(&mut b, packed.clone())?.cast::<u64>();
        let res = (packed.cast::<u64>() << TypedVal::lit(32u32))
            | sat.cast::<u64>() ^ (fork << TypedVal::lit(63u32));
        b.ret(res)
    })
    .unwrap();

    // Shared-ref snapshot vs &mut alias on the same local: mutating `dst` before reading
    // `snap` must still observe the pre-mutation value across interp, rust_emit, and C++!
    mb.func("mut_before_read", Ty::Int(Int::U32), false, |fb| {
        let snap = fb.param_typed::<u32>("snap", Pass::Ref)?;
        let dst = fb.param_typed::<u32>("dst", Pass::RefMut)?;
        let mut b = fb.body();
        b.assign_typed(&dst, dst.get() + TypedVal::lit(100u32))?;
        b.ret(snap.get() * TypedVal::lit(1000u32) + dst.get())
    })
    .unwrap();
    mb.func("ref_snapshot_alias", Ty::Int(Int::U32), false, |fb| {
        let seed = fb.param_typed::<u32>("seed", Pass::Value)?;
        let mut b = fb.body();
        let x = b.let_typed("x", seed.get())?;
        let r = b.call(
            "mut_before_read",
            vec![
                StagedArg::value(x.get()),
                StagedArg::place(x.place().into_staged()),
            ],
        )?;
        b.ret(r)
    })
    .unwrap();
    // Select(cond, x, y) is a C++ lvalue when both branches are locals; passing it as
    // `Arg::Value` to `Pass::Ref` must still snapshot `x` before `dst` mutates it.
    mb.func(
        "ref_select_snapshot_alias",
        Ty::Int(Int::U32),
        false,
        |fb| {
            let seed = fb.param_typed::<u32>("seed", Pass::Value)?;
            let mut b = fb.body();
            let x = b.let_typed("x", seed.get())?;
            let y = b.let_typed("y", TypedVal::lit(99u32))?;
            let sel = TypedVal::lit(true).select(x.get(), y.get());
            let r = b.call(
                "mut_before_read",
                vec![
                    StagedArg::value(sel),
                    StagedArg::place(x.place().into_staged()),
                ],
            )?;
            b.ret(r)
        },
    )
    .unwrap();

    // Dummy entry points so `c::emit` accepts the module too.
    let state_ty = Ty::Array(Box::new(Ty::Int(Int::U64)), 1);
    mb.func("successors", Ty::Int(Int::U32), true, |fb| {
        let _s = fb.param("s", state_ty.clone(), Pass::Ref)?;
        fb.body().ret(TypedVal::lit(0u32))
    })
    .unwrap();
    mb.func("invariants_hold", Ty::Int(Int::U32), false, |fb| {
        let _s = fb.param("s", state_ty.clone(), Pass::Ref)?;
        fb.body().ret(TypedVal::lit(0u32))
    })
    .unwrap();
    mb.func("fingerprint", Ty::Int(Int::U64), false, |fb| {
        let s = fb.param("s", state_ty, Pass::Ref)?;
        let mut b = fb.body();
        let w0 = s.get().index(StagedVal::u64(0))?;
        b.ret(w0)
    })
    .unwrap();

    let m = mb.finish().unwrap();
    let m_opt = optimize(&m);
    let it_raw = Interp::new(&m).unwrap();
    let it_opt = Interp::new(&m_opt).unwrap();

    let arith_inputs = [
        (0i64, 0i64),
        (i64::MIN, -1),
        (i64::MIN, 2),
        (i64::MAX, -7),
        (-123456789, 17),
        (42, -99),
    ];
    let control_inputs = [0u32, 1, 2, 3, 4, u32::MAX - 5];
    let abi_inputs = [
        (warpspec_abi::DISABLED, 0u32, 10u32, 20u32),
        (
            warpspec_abi::DISABLED,
            warpspec_abi::MULT_MAX + 5,
            u32::MAX - 1,
            5,
        ),
        (warpspec_abi::BUILT, 1, 100, 200),
        (warpspec_abi::BUILT, warpspec_abi::MULT_MAX, u32::MAX, 1),
        (
            warpspec_abi::BUILT,
            warpspec_abi::MULT_MAX + 1,
            u32::MAX - 10,
            10,
        ),
        (warpspec_abi::CONSTRAINED, 0, 0, 0),
        (warpspec_abi::OVERFLOW, 7, 5, u32::MAX),
    ];

    // Verify ABI helper outputs directly against `warpspec_abi` functions!
    let mut want_lines = Vec::new();
    for &(a, b) in &arith_inputs {
        let v1 = it_raw
            .call(
                "arith_all",
                &mut [
                    Value::Int(Int::I64, a.into()),
                    Value::Int(Int::I64, b.into()),
                ],
                None,
            )
            .unwrap()
            .bits()
            .unwrap() as u64;
        let v2 = it_opt
            .call(
                "arith_all",
                &mut [
                    Value::Int(Int::I64, a.into()),
                    Value::Int(Int::I64, b.into()),
                ],
                None,
            )
            .unwrap()
            .bits()
            .unwrap() as u64;
        assert_eq!(v1, v2, "arith_all opt mismatch for ({a}, {b})");
        want_lines.push(format!("arith {v1:016x}"));
    }
    for &seed in &control_inputs {
        let v1 = it_raw
            .call(
                "control_all",
                &mut [Value::Int(Int::U32, seed.into())],
                None,
            )
            .unwrap()
            .bits()
            .unwrap() as u32;
        let v2 = it_opt
            .call(
                "control_all",
                &mut [Value::Int(Int::U32, seed.into())],
                None,
            )
            .unwrap()
            .bits()
            .unwrap() as u32;
        assert_eq!(v1, v2, "control_all opt mismatch for {seed}");
        want_lines.push(format!("ctrl {v1:08x}"));
    }
    for &(out, cnt, a, b) in &abi_inputs {
        let v1 = it_raw
            .call(
                "abi_check",
                &mut [
                    Value::Int(Int::U32, out.into()),
                    Value::Int(Int::U32, cnt.into()),
                    Value::Int(Int::U32, a.into()),
                    Value::Int(Int::U32, b.into()),
                ],
                None,
            )
            .unwrap()
            .bits()
            .unwrap() as u64;
        let bo = warpspec_abi::build_outcome(out);
        let expected_packed = warpspec_abi::pack_build(bo, cnt);
        let expected_sat = warpspec_abi::saturating_copies_add(a, b);
        let expected_fork = u64::from(warpspec_abi::build_is_fork_overflow(expected_packed));
        let expected =
            ((u64::from(expected_packed)) << 32) | u64::from(expected_sat) ^ (expected_fork << 63);
        assert_eq!(
            v1, expected,
            "abi_check vs warpspec_abi for ({out}, {cnt}, {a}, {b})"
        );
        want_lines.push(format!("abi {v1:016x}"));
    }
    let snap_val = it_raw
        .call("ref_snapshot_alias", &mut [Value::Int(Int::U32, 7)], None)
        .unwrap()
        .bits()
        .unwrap() as u32;
    assert_eq!(snap_val, 7 * 1000 + 107);
    want_lines.push(format!("snap {snap_val:08x}"));
    let sel_snap_val = it_raw
        .call(
            "ref_select_snapshot_alias",
            &mut [Value::Int(Int::U32, 7)],
            None,
        )
        .unwrap()
        .bits()
        .unwrap() as u32;
    assert_eq!(sel_snap_val, 7 * 1000 + 107);
    want_lines.push(format!("selsnap {sel_snap_val:08x}"));

    // the wire format must preserve snapshots and wrapping arithmetic
    let wire = warpspec_lir::wire::to_string(&m, "builder").unwrap();
    let rt_mod = warpspec_lir::wire::from_str(&wire, "builder").unwrap();
    let it_rt = Interp::new(&rt_mod).expect("round-trip interp");
    assert_eq!(
        it_rt
            .call("ref_snapshot_alias", &mut [Value::Int(Int::U32, 7)], None)
            .unwrap()
            .bits(),
        Some(u128::from(snap_val))
    );
    assert_eq!(
        it_rt
            .call(
                "ref_select_snapshot_alias",
                &mut [Value::Int(Int::U32, 7)],
                None,
            )
            .unwrap()
            .bits(),
        Some(u128::from(sel_snap_val))
    );
    for &(a, b) in &arith_inputs {
        let orig = it_raw
            .call(
                "arith_all",
                &mut [
                    Value::Int(Int::I64, a.into()),
                    Value::Int(Int::I64, b.into()),
                ],
                None,
            )
            .unwrap();
        let rt = it_rt
            .call(
                "arith_all",
                &mut [
                    Value::Int(Int::I64, a.into()),
                    Value::Int(Int::I64, b.into()),
                ],
                None,
            )
            .unwrap();
        assert_eq!(orig, rt, "round-trip arith_all mismatch for ({a}, {b})");
    }

    // Verify `rust_emit` matches every single line under `-D warnings -C overflow-checks=on`.
    let dir = scratch("ops-abi");
    let emitted = emit_rust_with(
        &harness::probe(&m),
        &RustOptions {
            crate_attrs: false,
            ..RustOptions::default()
        },
    )
    .expect("emit_rust");
    let harness = format!(
        r#"#![allow(dead_code, unused_variables, unused_assignments, unreachable_code, unused_comparisons)]
mod m {{
{code}
}}
fn main() {{
    for &(a, b) in &{arith:?} {{
        println!("arith {{:016x}}", m::arith_all(a, b));
    }}
    for &s in &{ctrl:?} {{
        println!("ctrl {{:08x}}", m::control_all(s));
    }}
    for &(o, c, a, b) in &{abi:?} {{
        println!("abi {{:016x}}", m::abi_check(o, c, a, b));
    }}
    println!("snap {{:08x}}", m::ref_snapshot_alias(7u32));
    println!("selsnap {{:08x}}", m::ref_select_snapshot_alias(7u32));
}}
"#,
        code = emitted.code,
        arith = arith_inputs,
        ctrl = control_inputs,
        abi = abi_inputs,
    );
    let rs_path = dir.join("ops.rs");
    let exe_path = dir.join("ops");
    std::fs::write(&rs_path, harness).unwrap();
    let rs_stdout = compile_and_run_rust(&rs_path, &exe_path);
    let rs_lines: Vec<String> = rs_stdout.lines().map(|l| l.trim().to_string()).collect();
    assert_eq!(rs_lines, want_lines, "rust_emit disagreed with interp");

    // Verify `lir::c` (CUDA C++ host build) also emits and matches every single line!
    #[cfg(unix)]
    {
        let c_code = emit(&harness::gpu(&m), Dialect::Cuda).expect("emit CUDA C++");
        let host_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/host");
        let mut cpp = format!(
            "#include <cstdio>\n#include <cstdint>\n#define WS_W 1\n#include \"{}\"\n{c_code}\nint main() {{\n",
            host_dir.join("cuda_prelude.h").display()
        );
        for &(a, b) in &arith_inputs {
            let a_lit = if a == i64::MIN {
                "(-9223372036854775807ll - 1ll)".to_string()
            } else {
                format!("{a}ll")
            };
            let b_lit = if b == i64::MIN {
                "(-9223372036854775807ll - 1ll)".to_string()
            } else {
                format!("{b}ll")
            };
            cpp.push_str(&format!(
                "    printf(\"arith %016llx\\n\", (unsigned long long)m_arith_all({a_lit}, {b_lit}));\n"
            ));
        }
        for &s in &control_inputs {
            cpp.push_str(&format!(
                "    printf(\"ctrl %08x\\n\", (unsigned)m_control_all({s}u));\n"
            ));
        }
        for &(o, c, a, b) in &abi_inputs {
            cpp.push_str(&format!(
                "    printf(\"abi %016llx\\n\", (unsigned long long)m_abi_check({o}u, {c}u, {a}u, {b}u));\n"
            ));
        }
        cpp.push_str("    printf(\"snap %08x\\n\", (unsigned)m_ref_snapshot_alias(7u));\n");
        cpp.push_str(
            "    printf(\"selsnap %08x\\n\", (unsigned)m_ref_select_snapshot_alias(7u));\n",
        );
        cpp.push_str("    return 0;\n}\n");
        let cpp_path = dir.join("ops.cpp");
        let cpp_exe = dir.join("ops-cpp");
        std::fs::write(&cpp_path, cpp).unwrap();
        let cxx = std::env::var("CXX").unwrap_or_else(|_| "c++".into());
        let out = Command::new(&cxx)
            .args(["-std=c++17", "-O1", "-w", "-fsigned-char", "-o"])
            .arg(&cpp_exe)
            .arg(&cpp_path)
            .output()
            .expect("run c++");
        assert!(
            out.status.success(),
            "c++ failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        let run = Command::new(&cpp_exe).output().expect("run ops-cpp");
        assert!(run.status.success());
        let cpp_lines: Vec<String> = String::from_utf8(run.stdout)
            .unwrap()
            .lines()
            .map(|l| l.trim().to_string())
            .collect();
        assert_eq!(cpp_lines, want_lines, "CUDA C++ disagreed with interp");
    }

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn builder_rejects_all_malformed_constructs() {
    let mut mb = ModuleBuilder::new(CheckCoverage::UNPRUNED);

    // Invalid identifiers (empty, digit prefix, Rust 2024 keyword `gen`, `match`).
    for bad in ["", "123abc", "gen", "match", "a-b"] {
        assert!(matches!(
            mb.add_bool_const(bad, true),
            Err(BuildError::InvalidIdent(_))
        ));
    }

    // Duplicate constant & invalid constant value.
    mb.add_u32_const("C1", 5).unwrap();
    assert!(matches!(
        mb.add_u32_const("C1", 6),
        Err(BuildError::DuplicateConst(_))
    ));
    assert!(matches!(
        mb.add_const("BAD_VAL", Ty::Bool, ConstVal::Int(1)),
        Err(BuildError::InvalidConstVal { .. })
    ));
    assert!(matches!(
        mb.add_int_const("OOB", Int::U8, 256),
        Err(BuildError::IntOutOfRange { .. })
    ));
    assert!(matches!(
        mb.get_const("NOPE"),
        Err(BuildError::UnknownConst(_))
    ));

    // Undefined forward declaration caught on `finish()`.
    let mut mb_undef = ModuleBuilder::new(CheckCoverage::UNPRUNED);
    mb_undef
        .declare_func("missing", vec![], Ty::Unit, false)
        .unwrap();
    assert!(matches!(
        mb_undef.finish(),
        Err(BuildError::UndefinedFunc(_))
    ));

    // Signature mismatch between declaration and definition.
    mb.declare_func("f_sig", vec![(Pass::Value, Ty::Bool)], Ty::Unit, false)
        .unwrap();
    assert!(matches!(
        mb.func("f_sig", Ty::Int(Int::U32), false, |fb| {
            fb.body().ret(TypedVal::lit(0u32))
        }),
        Err(BuildError::SignatureMismatch { .. })
    ));

    // Duplicate function.
    mb.func("f_dup", Ty::Unit, false, |fb| fb.body().ret_unit())
        .unwrap();
    assert!(matches!(
        mb.func("f_dup", Ty::Unit, false, |fb| fb.body().ret_unit()),
        Err(BuildError::DuplicateFunc(_))
    ));

    // Type mismatches, arity mismatches, field OOB, shared ref write, missing sink,
    // invalid pass, invalid switch, invalid labels.
    mb.declare_func(
        "takes_mut",
        vec![(Pass::RefMut, Ty::Int(Int::U32))],
        Ty::Unit,
        false,
    )
    .unwrap();
    mb.func("checks", Ty::Unit, false, |fb| {
        let shared = fb.param("shared", Ty::Int(Int::U32), Pass::Ref)?;
        let mut b = fb.body();

        assert!(matches!(
            b.assign_local(&shared, StagedVal::u32(1)),
            Err(BuildError::WriteThroughSharedRef { .. })
        ));
        assert!(matches!(
            b.let_ref("mref", shared.place(), true),
            Err(BuildError::WriteThroughSharedRef { .. })
        ));
        assert!(matches!(
            b.call("takes_mut", vec![StagedArg::local_ref(&shared)]),
            Err(BuildError::WriteThroughSharedRef { .. })
        ));
        assert!(matches!(
            b.call("takes_mut", vec![StagedArg::value(StagedVal::u32(1))]),
            Err(BuildError::InvalidPass { .. })
        ));
        assert!(matches!(
            b.call("takes_mut", vec![]),
            Err(BuildError::ArityMismatch { .. })
        ));
        assert!(matches!(
            b.call("no_such_fn", vec![]),
            Err(BuildError::UnknownFunc(_))
        ));
        assert!(matches!(
            b.sink_generated(),
            Err(BuildError::MissingSink { .. })
        ));
        assert!(matches!(
            StagedVal::tuple(vec![StagedVal::u32(1)]).field(2),
            Err(BuildError::FieldOutOfBounds { index: 2, len: 1 })
        ));
        assert!(matches!(
            StagedVal::u32(1).wrapping_add(StagedVal::u64(1)),
            Err(BuildError::TypeMismatch { .. })
        ));
        assert!(matches!(
            StagedVal::intrinsic(Intrinsic::Abs, vec![StagedVal::u32(1)]),
            Err(BuildError::TypeMismatch { .. })
        ));
        assert!(matches!(
            StagedVal::try_int(Int::I8, 200),
            Err(BuildError::IntOutOfRange { .. })
        ));
        assert!(matches!(
            b.switch(StagedVal::u32(1), |sw| {
                sw.arm(&[1, 1], |a| a.ret_unit())
            }),
            Err(BuildError::InvalidSwitch(_))
        ));
        assert!(matches!(
            b.switch(StagedVal::u32(1), |sw| {
                sw.default(|a| a.ret_unit())?;
                sw.default(|a| a.ret_unit())
            }),
            Err(BuildError::InvalidSwitch(_))
        ));
        assert!(matches!(
            b.switch(StagedVal::u32(1), |sw| sw.arm(&[], |a| a.ret_unit())),
            Err(BuildError::InvalidSwitch(_))
        ));
        // Fallthrough switch arm and empty switch are rejected.
        assert!(matches!(
            b.switch(StagedVal::u32(1), |sw| sw.arm(&[1], |_| Ok(()))),
            Err(BuildError::InvalidSwitch(_))
        ));
        assert!(matches!(
            b.switch(StagedVal::u32(1), |sw| sw.default(|_| Ok(()))),
            Err(BuildError::InvalidSwitch(_))
        ));
        assert!(matches!(
            b.switch(StagedVal::u32(1), |_| Ok(())),
            Err(BuildError::InvalidSwitch(_))
        ));
        // Bare `break` leaving a switch arm is rejected.
        assert!(matches!(
            b.infinite_loop(|lp| {
                lp.switch(StagedVal::u32(1), |sw| sw.default(|a| a.break_loop()))
            }),
            Err(BuildError::ControlFlowCrossing(_))
        ));
        // Switch without a default arm is rejected so C/MSL cannot fall through, even if a
        // rejected default arm was attempted and its error swallowed by the callback.
        assert!(matches!(
            b.switch(StagedVal::u32(1), |sw| sw.arm(&[0], |a| a.ret_unit())),
            Err(BuildError::InvalidSwitch(_))
        ));
        assert!(matches!(
            b.switch(StagedVal::u32(1), |sw| {
                assert!(matches!(
                    sw.default(|_| Ok(())),
                    Err(BuildError::InvalidSwitch(_))
                ));
                sw.arm(&[0], |a| a.ret_unit())
            }),
            Err(BuildError::InvalidSwitch(_))
        ));
        // A rejected case arm must not reserve its case values for a subsequent retry.
        b.switch(StagedVal::u32(1), |sw| {
            assert!(matches!(
                sw.arm(&[5], |_| Ok(())),
                Err(BuildError::InvalidSwitch(_))
            ));
            sw.arm(&[5], |a| a.ret_unit())?;
            sw.default(|a| a.ret_unit())
        })?;
        // Value block that can fall through without exiting is rejected.
        assert!(matches!(
            b.expr_block(Ty::Unit, |_, _| Ok(())),
            Err(BuildError::ControlFlowCrossing(_))
        ));
        // Local handles cannot escape their lexical block scope.
        let mut escaped = None;
        b.block(|inner| {
            let tmp = inner.let_typed::<u32>("scoped", TypedVal::lit(9u32))?;
            escaped = Some(tmp);
            Ok(())
        })?;
        let escaped = escaped.unwrap();
        assert!(matches!(
            b.let_val("use_escaped", escaped.get()),
            Err(BuildError::OutOfScopeLocal(_))
        ));
        assert!(matches!(
            b.assign_typed(&escaped, TypedVal::lit(10u32)),
            Err(BuildError::OutOfScopeLocal(_))
        ));

        // Exit type mismatch and non-innermost label exit are rejected.
        assert!(matches!(
            b.labeled(|lb, outer| { lb.labeled(|inner_b, _| inner_b.exit_unit(outer)) }),
            Err(BuildError::InvalidLabel(_))
        ));
        assert!(matches!(
            b.expr_block(Ty::Int(Int::U32), |eb, lbl| {
                eb.exit_val(lbl, StagedVal::bool(true))
            }),
            Err(BuildError::TypeMismatch { .. })
        ));
        assert!(matches!(
            b.break_loop(),
            Err(BuildError::ControlFlowCrossing(_))
        ));
        assert!(matches!(
            b.labeled(|lb, _| lb.ret_unit()),
            Err(BuildError::ControlFlowCrossing(_))
        ));
        assert!(matches!(
            b.infinite_loop(|lp| lp.labeled(|lb, _| lb.break_loop())),
            Err(BuildError::ControlFlowCrossing(_))
        ));

        b.ret_unit()
    })
    .unwrap();

    // Invalid liveness tables (atom_names count mismatch) rejected cleanly.
    let mut bad_tables = BTreeMap::new();
    bad_tables.insert("atom_names".into(), Table::List(vec![]));
    bad_tables.insert("fair".into(), Table::List(vec![]));
    bad_tables.insert("init".into(), Table::List(vec![]));
    bad_tables.insert("action".into(), Table::List(vec![]));
    bad_tables.insert("checks".into(), Table::List(vec![]));
    bad_tables.insert("solutions".into(), Table::List(vec![]));
    assert!(matches!(
        mb.build_live(2, 0, bad_tables, |_| Ok(())),
        Err(BuildError::InvalidLiveness(_))
    ));

    // Defining a safety function with the same name as a previously defined liveness function
    // is rejected, and `Interp::new` also refuses duplicate safety/liveness names.
    let state_ty = Ty::Array(Box::new(Ty::Int(Int::U64)), 1);
    let bits_ty = Ty::Array(Box::new(Ty::Int(Int::U64)), 1);
    let mut mb_dup_live = ModuleBuilder::new(CheckCoverage::UNPRUNED);
    mb_dup_live
        .set_init(1, vec![0], 1)
        .set_check_deadlock(false);
    let mut ok_tables = BTreeMap::new();
    ok_tables.insert("atom_names".into(), Table::List(vec![]));
    ok_tables.insert("fair".into(), Table::List(vec![]));
    ok_tables.insert("init".into(), Table::List(vec![]));
    ok_tables.insert("action".into(), Table::List(vec![]));
    ok_tables.insert("checks".into(), Table::List(vec![]));
    ok_tables.insert("solutions".into(), Table::List(vec![]));
    mb_dup_live
        .build_live(0, 0, ok_tables.clone(), |lb| {
            lb.func("live_state", Ty::Int(Int::U32), |fb| {
                let _s = fb.param("s", state_ty.clone(), Pass::Ref)?;
                let _init = fb.param_typed::<bool>("init", Pass::Value)?;
                let _out = fb.param("out", bits_ty.clone(), Pass::RefMut)?;
                fb.body().ret(TypedVal::lit(0u32))
            })?;
            lb.func("live_step", Ty::Int(Int::U32), |fb| {
                let _s = fb.param("s", state_ty.clone(), Pass::Ref)?;
                let _t = fb.param("t", state_ty.clone(), Pass::Ref)?;
                let _real = fb.param_typed::<bool>("real", Pass::Value)?;
                let _out = fb.param("out", bits_ty.clone(), Pass::RefMut)?;
                fb.body().ret(TypedVal::lit(0u32))
            })?;
            lb.func("live_dup_helper", Ty::Int(Int::U32), |fb| {
                let _s = fb.param("s", state_ty.clone(), Pass::Ref)?;
                fb.body().ret(TypedVal::lit(0u32))
            })
        })
        .unwrap();
    // Missing `live_step` or wrong `live_state` signature in `build_live` is rejected.
    let mut mb_missing_step = ModuleBuilder::new(CheckCoverage::UNPRUNED);
    mb_missing_step.set_init(1, vec![0], 1);
    assert!(matches!(
        mb_missing_step.build_live(0, 0, ok_tables.clone(), |lb| {
            lb.func("live_state", Ty::Int(Int::U32), |fb| {
                let _s = fb.param("s", state_ty.clone(), Pass::Ref)?;
                let _init = fb.param_typed::<bool>("init", Pass::Value)?;
                let _out = fb.param("out", bits_ty.clone(), Pass::RefMut)?;
                fb.body().ret(TypedVal::lit(0u32))
            })
        }),
        Err(BuildError::InvalidLiveness(_))
    ));
    let mut mb_bad_sig = ModuleBuilder::new(CheckCoverage::UNPRUNED);
    mb_bad_sig.set_init(1, vec![0], 1);
    assert!(matches!(
        mb_bad_sig.build_live(0, 0, ok_tables.clone(), |lb| {
            lb.func("live_state", Ty::Int(Int::U32), |fb| {
                fb.body().ret(TypedVal::lit(0u32))
            })?;
            lb.func("live_step", Ty::Int(Int::U32), |fb| {
                fb.body().ret(TypedVal::lit(0u32))
            })
        }),
        Err(BuildError::InvalidLiveness(_))
    ));
    // Out-of-range parameter local in a raw `Live` passed via `set_liveness` returns `Err`, not panic.
    let mut mb_bad_local = ModuleBuilder::new(CheckCoverage::UNPRUNED);
    mb_bad_local.set_init(1, vec![0], 1);
    let mut bad_live = match mb_dup_live.clone().finish().unwrap().live {
        warpspec_lir::ir::Liveness::Lowered(l) => l,
        _ => unreachable!(),
    };
    bad_live.funcs[0].params[0].local = warpspec_lir::ir::Local(999);
    mb_bad_local.set_liveness(warpspec_lir::ir::Liveness::Lowered(bad_live));
    assert!(matches!(
        mb_bad_local.finish(),
        Err(BuildError::InvalidLiveness(_))
    ));
    // Non-unit function that can fall through without returning is rejected at build time.
    let mut mb_fallthrough = ModuleBuilder::new(CheckCoverage::UNPRUNED);
    assert!(matches!(
        mb_fallthrough.func("no_ret", Ty::Int(Int::U32), false, |_fb| Ok(())),
        Err(BuildError::MissingReturn { ref func, .. }) if func == "no_ret"
    ));
    // Non-unit function whose `if` lacks an `else` branch may fall through and is rejected.
    assert!(matches!(
        mb_fallthrough.func("partial_ret", Ty::Int(Int::U32), false, |fb| {
            let cond = fb.param_typed::<bool>("cond", Pass::Value)?;
            fb.body().if_then(cond.get(), |b| b.ret(TypedVal::lit(1u32)))
        }),
        Err(BuildError::MissingReturn { ref func, .. }) if func == "partial_ret"
    ));
    // Non-unit function whose `loop` breaks without returning is also rejected.
    assert!(matches!(
        mb_fallthrough.func("break_ret", Ty::Int(Int::U32), false, |fb| {
            fb.body().infinite_loop(|b| b.break_loop())
        }),
        Err(BuildError::MissingReturn { ref func, .. }) if func == "break_ret"
    ));
    // Empty-tuple `Ty::Tuple(vec![])` fallthrough is rejected too (matching `Interp::eval`,
    // which only permits implicit fallthrough for `Ty::Unit`).
    assert!(matches!(
        mb_fallthrough.func("empty_tuple_ret", Ty::Tuple(vec![]), false, |_fb| Ok(())),
        Err(BuildError::MissingReturn { ref func, .. }) if func == "empty_tuple_ret"
    ));
    // Unit function with an empty body is still accepted.
    assert!(
        mb_fallthrough
            .func("unit_ok", Ty::Unit, false, |_fb| Ok(()))
            .is_ok()
    );
    assert!(matches!(
        mb_dup_live.func("live_dup_helper", Ty::Int(Int::U32), false, |fb| {
            fb.body().ret(TypedVal::lit(1u32))
        }),
        Err(BuildError::DuplicateFunc(_))
    ));

    let mut dup_raw = mb_dup_live.finish().unwrap();
    // Splicing identical `live.funcs` into `funcs` (as `cuda/tests/live.rs` does) is accepted by `Interp::new`.
    let mut spliced_same = dup_raw.clone();
    if let warpspec_lir::ir::Liveness::Lowered(l) = &dup_raw.live {
        spliced_same.funcs.extend(l.funcs.iter().cloned());
    }
    assert!(Interp::new(&spliced_same).is_ok());

    // Conflicting duplicate between `funcs` and `live.funcs` is rejected by both `Interp` and the verifier.
    let mut dup_f = match &dup_raw.live {
        warpspec_lir::ir::Liveness::Lowered(l) => l.funcs[2].clone(),
        _ => unreachable!(),
    };
    dup_f.name = "live_dup_helper".into();
    dup_f.body.stmts = vec![warpspec_lir::ir::Stmt::Return(Some(
        warpspec_lir::ir::Expr {
            kind: warpspec_lir::ir::ExprKind::Int(99),
            ty: Ty::Int(Int::U32),
        },
    ))];
    dup_raw.funcs.push(dup_f);
    assert!(matches!(
        Interp::new(&dup_raw),
        Err(interp::Error::Malformed(_))
    ));
    assert!(matches!(
        verify_probe(dup_raw),
        Err(VerifyError::Malformed { item, .. }) if item == "live_dup_helper"
    ));

    // Inline `sink_pruned` without lowered checks on pruned states is rejected by `finish`.
    let mut mb_unmarked_pruned = ModuleBuilder::new(CheckCoverage::UNPRUNED);
    mb_unmarked_pruned.set_init(1, vec![0], 1);
    mb_unmarked_pruned
        .func("successors", Ty::Int(Int::U32), true, |fb| {
            let mut b = fb.body();
            b.sink_pruned(TypedVal::lit(1u32))?;
            b.ret(TypedVal::lit(0u32))
        })
        .unwrap();
    assert!(matches!(
        mb_unmarked_pruned.finish(),
        Err(BuildError::InvalidMeta(_))
    ));
    // Explicit `HAS_PRUNED_CHECKS = false` disagreeing with the checks the module holds is rejected.
    let mut mb_bad_hpc = ModuleBuilder::new(CheckCoverage::Complete(PrunedChecks::Lowered(
        PrunedCodes::canonical(vec![1]),
    )));
    mb_bad_hpc.set_init(1, vec![0], 1);
    mb_bad_hpc
        .add_bool_const("HAS_PRUNED_CHECKS", false)
        .unwrap();
    assert!(matches!(
        mb_bad_hpc.finish(),
        Err(BuildError::InvalidConstVal { ref name, .. }) if name == "HAS_PRUNED_CHECKS"
    ));
    // Foreign `ConstRef` from another `ModuleBuilder` (different type, missing, or even same
    // name and same type with a different value) is rejected with `BuildError::ForeignConst`.
    let mut mb_const_a = ModuleBuilder::new(CheckCoverage::UNPRUNED);
    let foreign_k = mb_const_a.add_u32_const("K", 1).unwrap();
    let mut mb_const_b = ModuleBuilder::new(CheckCoverage::UNPRUNED);
    mb_const_b.add_u64_const("K", 0).unwrap();
    assert!(matches!(
        mb_const_b.func("bad_foreign_const", Ty::Int(Int::U64), false, |fb| {
            let v = foreign_k.val().bit_not()?.cast(Int::U64)?;
            fb.body().ret(v)
        }),
        Err(BuildError::ForeignConst(_))
    ));
    let mut mb_const_same_ty = ModuleBuilder::new(CheckCoverage::UNPRUNED);
    mb_const_same_ty.add_u32_const("K", 2).unwrap();
    assert!(matches!(
        mb_const_same_ty.func("bad_foreign_same_ty", Ty::Int(Int::U32), false, |fb| {
            fb.body().ret(foreign_k.val())
        }),
        Err(BuildError::ForeignConst(_))
    ));
    let mut mb_const_c = ModuleBuilder::new(CheckCoverage::UNPRUNED);
    assert!(matches!(
        mb_const_c.func("bad_missing_const", Ty::Int(Int::U32), false, |fb| {
            fb.body().ret(foreign_k.val())
        }),
        Err(BuildError::ForeignConst(_))
    ));
    // Cloned `ModuleBuilder` gets a fresh `mod_id`, and `BlockBuilder::const_val` carries it too.
    let mut mb_orig = ModuleBuilder::new(CheckCoverage::UNPRUNED);
    let mut mb_cloned = mb_orig.clone();
    let orig_k = mb_orig.add_u32_const("K", 1).unwrap();
    mb_cloned.add_u32_const("K", 2).unwrap();
    assert!(matches!(
        mb_cloned.func("bad_cloned_const_ref", Ty::Int(Int::U32), false, |fb| {
            fb.body().ret(orig_k.val())
        }),
        Err(BuildError::ForeignConst(_))
    ));
    let mut leaked_const_val: Option<StagedVal> = None;
    mb_orig
        .func("capture_const", Ty::Int(Int::U32), false, |fb| {
            let v = fb.body().const_val("K")?;
            leaked_const_val = Some(v.clone());
            fb.body().ret(v)
        })
        .unwrap();
    assert!(matches!(
        mb_cloned.func("bad_leaked_const_val", Ty::Int(Int::U32), false, |fb| {
            fb.body().ret(leaked_const_val.clone().unwrap())
        }),
        Err(BuildError::ForeignConst(_))
    ));
    // Aliased `&mut` + `&` call arguments (`helper(&mut x, &x)`) are rejected at build time so
    // C++/CUDA/MSL and `Interp` can never disagree on aliasing.
    let mut mb_alias = ModuleBuilder::new(CheckCoverage::UNPRUNED);
    mb_alias
        .func("helper", Ty::Int(Int::U32), false, |fb| {
            let a = fb.param_typed::<u32>("a", Pass::RefMut)?;
            let b = fb.param_typed::<u32>("b", Pass::Ref)?;
            let mut body = fb.body();
            body.assign_typed(&a, TypedVal::lit(1u32))?;
            body.ret(b.get())
        })
        .unwrap();
    assert!(matches!(
        mb_alias.func("bad_alias_call", Ty::Int(Int::U32), false, |fb| {
            let mut b = fb.body();
            let x = b.let_typed("x", TypedVal::lit(0u32))?;
            let r = b.call(
                "helper",
                vec![
                    StagedArg::place(x.place().into_staged()),
                    StagedArg::place(x.place().into_staged()),
                ],
            )?;
            b.ret(r)
        }),
        Err(BuildError::InvalidPass { .. })
    ));

    let mut mb_mismatch = ModuleBuilder::new(CheckCoverage::UNPRUNED);
    mb_mismatch.set_check_deadlock(true);
    mb_mismatch.add_bool_const("CHECK_DEADLOCK", false).unwrap();
    assert!(matches!(
        mb_mismatch.finish(),
        Err(BuildError::InvalidConstVal { ref name, .. }) if name == "CHECK_DEADLOCK"
    ));

    // Non-canonical `W` type (e.g. `u32` instead of `u64`/`usize`) is rejected by `finish`.
    let mut mb_bad_w_ty = ModuleBuilder::new(CheckCoverage::UNPRUNED);
    mb_bad_w_ty.set_init(1, vec![0], 1);
    mb_bad_w_ty.add_u32_const("W", 1).unwrap();
    assert!(matches!(
        mb_bad_w_ty.finish(),
        Err(BuildError::InvalidConstVal { ref name, .. }) if name == "W"
    ));
    // Non-canonical `INIT` element type (`[[u32; 1]; 1]` instead of `[[u64; 1]; 1]`) is rejected.
    let mut mb_bad_init_ty = ModuleBuilder::new(CheckCoverage::UNPRUNED);
    mb_bad_init_ty.set_init(1, vec![0], 1);
    mb_bad_init_ty
        .add_const(
            "INIT",
            Ty::Array(Box::new(Ty::Array(Box::new(Ty::Int(Int::U32)), 1)), 1),
            ConstVal::Array(vec![ConstVal::Array(vec![ConstVal::Int(0)])]),
        )
        .unwrap();
    assert!(matches!(
        mb_bad_init_ty.finish(),
        Err(BuildError::InvalidConstVal { ref name, .. }) if name == "INIT"
    ));
    // Even an explicit `INIT` constant whose type and values match `meta.init` is rejected
    // because `INIT` is owned exclusively by `Meta`.
    let mut mb_matching_init = ModuleBuilder::new(CheckCoverage::UNPRUNED);
    mb_matching_init.set_init(1, vec![0], 1);
    mb_matching_init
        .add_const(
            "INIT",
            Ty::Array(Box::new(Ty::Array(Box::new(Ty::Int(Int::U64)), 1)), 1),
            ConstVal::Array(vec![ConstVal::Array(vec![ConstVal::Int(0)])]),
        )
        .unwrap();
    assert!(matches!(
        mb_matching_init.finish(),
        Err(BuildError::InvalidConstVal { ref name, .. }) if name == "INIT"
    ));
    // `sink_emit` with the wrong word count (`[u64; 1]` when `W = 2`) is rejected.
    let mut mb_bad_emit_w = ModuleBuilder::new(CheckCoverage::UNPRUNED);
    mb_bad_emit_w.set_init(2, vec![0, 0], 1);
    assert!(matches!(
        mb_bad_emit_w.func("successors", Ty::Int(Int::U32), true, |fb| {
            let mut b = fb.body();
            b.sink_emit(StagedVal::array(
                Ty::Int(Int::U64),
                vec![StagedVal::u64(0)],
            )?)?;
            b.ret(TypedVal::lit(0u32))
        }),
        Err(BuildError::TypeMismatch {
            context: "sink.emit",
            ..
        })
    ));
    // Also rejected in `finish()` if `set_init(2, ...)` is called AFTER defining `successors`.
    let mut mb_bad_emit_late = ModuleBuilder::new(CheckCoverage::UNPRUNED);
    mb_bad_emit_late
        .func("successors", Ty::Int(Int::U32), true, |fb| {
            let mut b = fb.body();
            b.sink_emit(StagedVal::array(
                Ty::Int(Int::U64),
                vec![StagedVal::u64(0)],
            )?)?;
            b.ret(TypedVal::lit(0u32))
        })
        .unwrap();
    mb_bad_emit_late.set_init(2, vec![0, 0], 1);
    assert!(matches!(
        mb_bad_emit_late.finish(),
        Err(BuildError::TypeMismatch {
            context: "sink.emit",
            ..
        })
    ));
    // Partial initial-state rows (`meta.init.len()` not a multiple of `meta.words`) are rejected
    // even when no explicit `INIT` constant is declared.
    let mut mb_partial_init = ModuleBuilder::new(CheckCoverage::UNPRUNED);
    mb_partial_init.set_init(2, vec![7], 1);
    assert!(matches!(
        mb_partial_init.finish(),
        Err(BuildError::InvalidMeta(_))
    ));
    // Foreign label handle saved from function A's `labeled` block cannot exit function B's block.
    let mut mb_lbl = ModuleBuilder::new(CheckCoverage::UNPRUNED);
    let mut leaked_lbl = None;
    mb_lbl
        .func("lbl_a", Ty::Unit, false, |fb| {
            fb.body().labeled(|bb, lbl| {
                leaked_lbl = Some(lbl);
                bb.exit_unit(lbl)
            })
        })
        .unwrap();
    assert!(matches!(
        mb_lbl.func("lbl_b", Ty::Unit, false, |fb| {
            fb.body().labeled(|bb, _| bb.exit_unit(leaked_lbl.unwrap()))
        }),
        Err(BuildError::InvalidLabel(_))
    ));
    // Reserved metadata constant name `HAS_PRUNED_CHECKS` cannot be used as a function name.
    assert!(matches!(
        mb_lbl.func("HAS_PRUNED_CHECKS", Ty::Int(Int::U32), false, |fb| {
            fb.body().ret(TypedVal::lit(0u32))
        }),
        Err(BuildError::InvalidIdent(_))
    ));
    // Adding parameters after calling `fb.body()` (which would invalidate staged self-calls) is rejected.
    assert!(matches!(
        mb_lbl.func("late_param", Ty::Int(Int::U32), false, |fb| {
            let staged = fb.body().call("late_param", vec![])?;
            let _p = fb.param_typed::<u32>("x", Pass::Value)?;
            fb.body().ret(staged)
        }),
        Err(BuildError::SignatureMismatch { ref func, .. }) if func == "late_param"
    ));

    let mut mb_init_gen = ModuleBuilder::new(CheckCoverage::UNPRUNED);
    mb_init_gen.set_init(1, vec![0], 5);
    mb_init_gen.add_u64_const("INIT_GENERATED", 1).unwrap();
    assert!(matches!(
        mb_init_gen.finish(),
        Err(BuildError::InvalidConstVal { ref name, .. }) if name == "INIT_GENERATED"
    ));

    let mut mb_init_states = ModuleBuilder::new(CheckCoverage::UNPRUNED);
    mb_init_states.set_init(1, vec![0], 1);
    mb_init_states
        .add_const(
            "INIT",
            Ty::Array(Box::new(Ty::Array(Box::new(Ty::Int(Int::U64)), 1)), 1),
            ConstVal::Array(vec![ConstVal::Array(vec![ConstVal::Int(99)])]),
        )
        .unwrap();
    assert!(matches!(
        mb_init_states.finish(),
        Err(BuildError::InvalidConstVal { ref name, .. }) if name == "INIT"
    ));
    let mut mb_init_at = ModuleBuilder::new(CheckCoverage::UNPRUNED);
    mb_init_at.set_init(1, vec![0], 1);
    mb_init_at.meta_mut().init_at = vec![0];
    mb_init_at.add_u32_table("INIT_AT", &[0]).unwrap();
    assert!(matches!(
        mb_init_at.finish(),
        Err(BuildError::InvalidConstVal { ref name, .. }) if name == "INIT_AT"
    ));

    for reserved_meta_const in [
        "INVARIANT_NAMES",
        "INIT_EVAL_ERROR",
        "INIT_CONSTRAINT_ERROR",
    ] {
        let mut mb_res = ModuleBuilder::new(CheckCoverage::UNPRUNED);
        mb_res.add_u32_const(reserved_meta_const, 0).unwrap();
        assert!(matches!(
            mb_res.finish(),
            Err(BuildError::InvalidConstVal { ref name, .. }) if name == reserved_meta_const
        ));
    }

    // LiveBuilder rejects colliding mapped names (`live_state` + `state`) and live constant names (`ON`).
    let mut mb_live_col = ModuleBuilder::new(CheckCoverage::UNPRUNED);
    let mut empty_tables = BTreeMap::new();
    empty_tables.insert("atom_names".into(), Table::List(vec![]));
    empty_tables.insert("fair".into(), Table::List(vec![]));
    empty_tables.insert("init".into(), Table::List(vec![]));
    empty_tables.insert("action".into(), Table::List(vec![]));
    empty_tables.insert("checks".into(), Table::List(vec![]));
    empty_tables.insert("solutions".into(), Table::List(vec![]));
    assert!(matches!(
        mb_live_col.build_live(0, 0, empty_tables.clone(), |lb| {
            lb.func("live_state", Ty::Int(Int::U32), |fb| {
                fb.body().ret(TypedVal::lit(0u32))
            })?;
            lb.func("state", Ty::Int(Int::U32), |fb| {
                fb.body().ret(TypedVal::lit(0u32))
            })
        }),
        Err(BuildError::InvalidIdent(_))
    ));
    assert!(matches!(
        mb_live_col.build_live(0, 0, empty_tables.clone(), |lb| {
            lb.func("ON", Ty::Int(Int::U32), |fb| {
                fb.body().ret(TypedVal::lit(0u32))
            })
        }),
        Err(BuildError::DuplicateFunc(_))
    ));
    // Bare hook spelling `init` is rejected even when `live_init` is absent.
    assert!(matches!(
        mb_live_col.build_live(0, 0, empty_tables, |lb| {
            lb.func("init", Ty::Int(Int::U32), |fb| {
                fb.body().ret(TypedVal::lit(0u32))
            })
        }),
        Err(BuildError::InvalidIdent(_))
    ));
    // Top-level function colliding with reserved metadata item `INVARIANT_NAMES` is rejected.
    let mut mb_fn_meta = ModuleBuilder::new(CheckCoverage::UNPRUNED);
    assert!(matches!(
        mb_fn_meta.func("INVARIANT_NAMES", Ty::Unit, false, |fb| fb
            .body()
            .ret_unit()),
        Err(BuildError::InvalidIdent(_))
    ));

    // Local handles captured from one function cannot be used in another function.
    let mut mb_foreign = ModuleBuilder::new(CheckCoverage::UNPRUNED);
    let mut stolen_local = None;
    let mut stolen_typed = None;
    mb_foreign
        .func("owner_a", Ty::Int(Int::U32), false, |fb| {
            let x = fb.param_typed::<u32>("x", Pass::Value)?;
            stolen_local = Some(x.to_staged());
            stolen_typed = Some(x.clone());
            fb.body().ret(x.get())
        })
        .unwrap();
    let stolen_local = stolen_local.unwrap();
    let stolen_typed = stolen_typed.unwrap();
    mb_foreign
        .func("owner_b", Ty::Int(Int::U32), false, |fb| {
            let y = fb.param_typed::<u32>("y", Pass::Value)?;
            let mut b = fb.body();
            assert!(matches!(
                b.assign_local(&stolen_local, StagedVal::u32(5)),
                Err(BuildError::ForeignLocal(_))
            ));
            assert!(matches!(
                b.assign_typed(&stolen_typed, TypedVal::lit(5u32)),
                Err(BuildError::ForeignLocal(_))
            ));
            assert!(matches!(
                b.let_val("copy", stolen_local.get()),
                Err(BuildError::ForeignLocal(_))
            ));
            assert!(matches!(
                b.ret(y.get() + stolen_typed.get()),
                Err(BuildError::ForeignLocal(_))
            ));
            b.ret(y.get())
        })
        .unwrap();
}

#[test]
fn abi_helpers_evaluate_effectful_operands_once() {
    let mut mb = ModuleBuilder::new(CheckCoverage::UNPRUNED);
    // Increments `counter` and returns its pre-increment value.
    mb.func("tick", Ty::Int(Int::U32), false, |fb| {
        let counter = fb.param_typed::<u32>("counter", Pass::RefMut)?;
        let mut b = fb.body();
        let prev = b.let_typed("prev", counter.get())?;
        b.assign_typed(&counter, prev.get() + TypedVal::lit(1u32))?;
        b.ret(prev.get())
    })
    .unwrap();
    mb.func(
        "run_once",
        Ty::Tuple(vec![Ty::Int(Int::U32); 4]),
        false,
        |fb| {
            let seed = fb.param_typed::<u32>("seed", Pass::Value)?;
            let mut b = fb.body();
            let c = b.let_typed("c", seed.get())?;
            let next_count = TypedVal::<u32>::from_val(
                b.call("tick", vec![StagedArg::place(c.place().into_staged())])?,
            )?;
            // `pack_build` must evaluate `next_count` once: when `seed == MULT_MAX`, the
            // returned pre-increment count is `MULT_MAX` (valid!), NOT `MULT_MAX + 1` (fork overflow!).
            let packed = abi::pack_build(&mut b, TypedVal::lit(warpspec_abi::BUILT), next_count)?;
            let fork = abi::is_fork_overflow(&mut b, packed.clone())?.cast::<u32>();
            let next_add = TypedVal::<u32>::from_val(
                b.call("tick", vec![StagedArg::place(c.place().into_staged())])?,
            )?;
            let sat = abi::saturating_add_u32(&mut b, TypedVal::lit(10u32), next_add)?;
            b.ret(StagedVal::tuple(vec![
                packed.into_val(),
                fork.into_val(),
                sat.into_val(),
                c.get().into_val(),
            ]))
        },
    )
    .unwrap();

    let m = mb.finish().unwrap();
    let it = Interp::new(&m).unwrap();
    let res = it
        .call(
            "run_once",
            &mut [Value::Int(Int::U32, i128::from(warpspec_abi::MULT_MAX))],
            None,
        )
        .unwrap();
    let expected_packed =
        warpspec_abi::pack_build(warpspec_abi::BuildOutcome::Built, warpspec_abi::MULT_MAX);
    // `tick` ran exactly twice: once returning MULT_MAX (c -> MULT_MAX + 1), once returning
    // MULT_MAX + 1 (c -> MULT_MAX + 2).
    assert_eq!(
        res,
        Value::Tuple(vec![
            Value::Int(Int::U32, i128::from(expected_packed)),
            Value::Int(Int::U32, 0),
            Value::Int(Int::U32, i128::from(10u32 + warpspec_abi::MULT_MAX + 1)),
            Value::Int(Int::U32, i128::from(warpspec_abi::MULT_MAX + 2)),
        ])
    );

    // Confirm emitted Rust produces the exact same tuple under `-D warnings -C overflow-checks=on`.
    let dir = scratch("abi-once");
    let emitted = emit_rust_with(
        &harness::probe(&m),
        &RustOptions {
            crate_attrs: false,
            ..RustOptions::default()
        },
    )
    .unwrap();
    let harness = format!(
        r#"#![allow(dead_code, unused_variables, unused_assignments, unreachable_code, unused_comparisons)]
mod m {{
{code}
}}
fn main() {{
    let (p, f, s, c) = m::run_once({mm}u32);
    println!("{{p}} {{f}} {{s}} {{c}}");
}}
"#,
        code = emitted.code,
        mm = warpspec_abi::MULT_MAX
    );
    let rs_path = dir.join("abi_once.rs");
    let exe_path = dir.join("abi_once");
    std::fs::write(&rs_path, harness).unwrap();
    let stdout = compile_and_run_rust(&rs_path, &exe_path);
    assert_eq!(
        stdout.trim(),
        format!(
            "{} 0 {} {}",
            expected_packed,
            10u32 + warpspec_abi::MULT_MAX + 1,
            warpspec_abi::MULT_MAX + 2
        )
    );
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn c_emitter_hoists_nested_blocks_without_lambdas_for_msl_and_cuda() {
    let mut mb = ModuleBuilder::new(CheckCoverage::UNPRUNED);
    mb.set_init(1, vec![0u64], 1);
    mb.set_check_deadlock(false);
    mb.add_abi_model_consts().unwrap();
    let state_ty = Ty::Array(Box::new(Ty::Int(Int::U64)), 1);

    // Helper using nested ExprKind::Block, Stmt::Labeled with exits from inside Loop/While/Switch,
    // short-circuiting && / || / Select over blocks with side effects, and a While loop whose
    // condition is an expression block.
    mb.func("nested_blocks", Ty::Int(Int::U64), false, |fb| {
        let x = fb.param_typed::<u64>("x", Pass::Value)?;
        let mut b = fb.body();
        let side = b.let_typed::<u64>("side", TypedVal::lit(0u64))?;

        // 1. Expression block with an inner loop exiting the block early (witness/rec pattern).
        let loop_res = b.expr_block(Ty::Int(Int::U64), |eb, lbl| {
            let i = eb.let_typed::<u64>("i", TypedVal::lit(0u64))?;
            let acc = eb.let_typed::<u64>("acc", TypedVal::lit(0u64))?;
            eb.infinite_loop(|lb| {
                let cur = lb.let_typed::<u64>("cur", i.get())?;
                lb.if_then(cur.get().ge(x.get()), |tb| tb.exit_val(lbl, acc.get()))?;
                lb.assign_typed(&acc, acc.get() + cur.get() * TypedVal::lit(3u64))?;
                lb.if_then(cur.get().eq(TypedVal::lit(5u64)), |tb| {
                    tb.exit_val(lbl, acc.get() + TypedVal::lit(100u64))
                })?;
                lb.assign_typed(&i, cur.get() + TypedVal::lit(1u64))
            })?;
            eb.exit_val(lbl, acc.get())
        })?;
        let r1 = b.let_typed::<u64>("r1", TypedVal::from_val(loop_res)?)?;

        // 2. Labeled statement block exiting from inside a switch inside a while loop.
        let sw_acc = b.let_typed::<u64>("sw_acc", TypedVal::lit(0u64))?;
        b.labeled(|eb, lbl| {
            let k = eb.let_typed::<u64>("k", TypedVal::lit(0u64))?;
            eb.while_loop(k.get().lt(TypedVal::lit(6u64)), |wb| {
                let rem = wb.let_typed::<u64>("rem", k.get() % TypedVal::lit(4u64))?;
                wb.switch(rem.get(), |sw| {
                    sw.arm(&[0, 1], |ab| {
                        ab.assign_typed(&sw_acc, sw_acc.get() + k.get())?;
                        ab.if_then(k.get().eq(x.get()), |tb| tb.exit_unit(lbl))?;
                        ab.assign_typed(&k, k.get() + TypedVal::lit(1u64))?;
                        ab.continue_loop()
                    })?;
                    sw.default(|db| {
                        db.assign_typed(&sw_acc, sw_acc.get() + TypedVal::lit(10u64))?;
                        db.assign_typed(&k, k.get() + TypedVal::lit(1u64))?;
                        db.continue_loop()
                    })
                })
            })
        })?;

        // 3. Short-circuiting && and || whose RHS is an expression block mutating `side`.
        let sc_and_rhs = b.expr_block(Ty::Bool, |eb, lbl| {
            eb.assign_typed(&side, side.get() + TypedVal::lit(1u64))?;
            eb.exit_val(lbl, TypedVal::lit(true))
        })?;
        let sc_and = b.let_typed::<bool>(
            "sc_and",
            x.get()
                .gt(TypedVal::lit(2u64))
                .and(TypedVal::<bool>::from_val(sc_and_rhs)?),
        )?;

        let sc_or_rhs = b.expr_block(Ty::Bool, |eb, lbl| {
            eb.assign_typed(&side, side.get() + TypedVal::lit(10u64))?;
            eb.exit_val(lbl, TypedVal::lit(false))
        })?;
        let sc_or = b.let_typed::<bool>(
            "sc_or",
            x.get()
                .eq(TypedVal::lit(0u64))
                .or(TypedVal::<bool>::from_val(sc_or_rhs)?),
        )?;

        // 4. Select whose branches are expression blocks mutating `side`.
        let sel_t = b.expr_block(Ty::Int(Int::U64), |eb, lbl| {
            eb.assign_typed(&side, side.get() + TypedVal::lit(100u64))?;
            eb.exit_val(lbl, TypedVal::lit(7u64))
        })?;
        let sel_f = b.expr_block(Ty::Int(Int::U64), |eb, lbl| {
            eb.assign_typed(&side, side.get() + TypedVal::lit(1000u64))?;
            eb.exit_val(lbl, TypedVal::lit(9u64))
        })?;
        let sel_val = b.let_typed::<u64>(
            "sel_val",
            sc_and.get().select(
                TypedVal::<u64>::from_val(sel_t)?,
                TypedVal::<u64>::from_val(sel_f)?,
            ),
        )?;

        // 5. While loop whose condition is an expression block.
        let w_cnt = b.let_typed::<u64>("w_cnt", TypedVal::lit(0u64))?;
        let w_cond = b.expr_block(Ty::Bool, |eb, lbl| {
            let ok = w_cnt.get().lt(x.get() % TypedVal::lit(4u64));
            eb.if_then(ok, |tb| {
                tb.assign_typed(&side, side.get() + TypedVal::lit(10000u64))?;
                tb.exit_val(lbl, TypedVal::lit(true))
            })?;
            eb.exit_val(lbl, TypedVal::lit(false))
        })?;
        b.while_loop(TypedVal::<bool>::from_val(w_cond)?, |wb| {
            wb.assign_typed(&w_cnt, w_cnt.get() + TypedVal::lit(1u64))
        })?;

        // Combine all results (including an expression block in binary RHS with non-trivial LHS).
        let bonus = b.expr_block(Ty::Int(Int::U64), |eb, lbl| {
            eb.exit_val(lbl, sc_or.get().cast::<u64>())
        })?;
        let out = r1.get()
            + sw_acc.get()
            + sel_val.get()
            + side.get()
            + w_cnt.get()
            + TypedVal::<u64>::from_val(bonus)?;
        b.ret(out)
    })
    .unwrap();

    // Minimal BFS entry points that exercise `nested_blocks` on every state.
    mb.func(
        "enabled",
        Ty::Array(Box::new(Ty::Int(Int::U64)), 1),
        false,
        |fb| {
            let s = fb.param("s", state_ty.clone(), Pass::Ref)?;
            let mut b = fb.body();
            let cur = TypedVal::<u64>::from_val(s.get().index(StagedVal::u64(0))?)?;
            let bit = cur.lt(TypedVal::lit(8u64)).cast::<u64>();
            b.ret(StagedVal::array(Ty::Int(Int::U64), vec![bit.into_val()])?)
        },
    )
    .unwrap();
    mb.func("build", Ty::Int(Int::U32), false, |fb| {
        let s = fb.param("s", state_ty.clone(), Pass::Ref)?;
        let t = fb.param("t", state_ty.clone(), Pass::RefMut)?;
        let _k = fb.param_typed::<u32>("k", Pass::Value)?;
        let mut b = fb.body();
        let cur = TypedVal::<u64>::from_val(s.get().index(StagedVal::u64(0))?)?;
        let next = cur.clone() + TypedVal::lit(1u64);
        let _chk = b.let_val("chk", b.call("nested_blocks", vec![StagedArg::value(cur)])?)?;
        b.assign(t.place().index(StagedVal::u64(0))?, next)?;
        let packed = abi::pack_build(
            &mut b,
            TypedVal::lit(warpspec_abi::BUILT),
            TypedVal::lit(1u32),
        )?;
        b.ret(packed)
    })
    .unwrap();
    mb.func("successors", Ty::Int(Int::U32), true, |fb| {
        let s = fb.param("s", state_ty.clone(), Pass::Ref)?;
        let mut b = fb.body();
        let cur = TypedVal::<u64>::from_val(s.get().index(StagedVal::u64(0))?)?;
        b.if_then(cur.lt(TypedVal::lit(8u64)), |tb| {
            let t = tb.let_val("t", s.get())?;
            let _r = tb.let_val(
                "r",
                tb.call(
                    "build",
                    vec![
                        StagedArg::local_ref(&s),
                        StagedArg::local_ref(&t),
                        StagedArg::value(TypedVal::lit(0u32)),
                    ],
                )?,
            )?;
            tb.sink_generated()?;
            tb.sink_emit(t.get())?;
            tb.ret(TypedVal::lit(1u32))
        })?;
        b.ret(TypedVal::lit(0u32))
    })
    .unwrap();
    mb.func("invariants_hold", Ty::Int(Int::U32), false, |fb| {
        let s = fb.param("s", state_ty.clone(), Pass::Ref)?;
        let mut b = fb.body();
        let cur = s.get().index(StagedVal::u64(0))?;
        let _v = b.let_val("v", b.call("nested_blocks", vec![StagedArg::value(cur)])?)?;
        b.ret(TypedVal::lit(0u32))
    })
    .unwrap();
    mb.func("fingerprint", Ty::Int(Int::U64), false, |fb| {
        let s = fb.param("s", state_ty.clone(), Pass::Ref)?;
        let mut b = fb.body();
        let cur = TypedVal::<u64>::from_val(s.get().index(StagedVal::u64(0))?)?;
        let h = TypedVal::<u64>::from_val(
            b.call("nested_blocks", vec![StagedArg::value(cur.clone())])?,
        )?;
        b.ret(cur ^ h)
    })
    .unwrap();

    let m = mb.finish().unwrap();

    // Verify neither MSL nor CUDA C++ emits C++ lambdas, GNU statement expressions, or goto.
    for dialect in [Dialect::Msl, Dialect::Cuda] {
        let code = emit(&harness::gpu(&m), dialect).expect("emit succeeds");
        assert!(
            !code.contains("[&]"),
            "{dialect:?} emitted a C++ lambda:\n{code}"
        );
        assert!(
            !code.contains("({"),
            "{dialect:?} emitted a GNU statement expression:\n{code}"
        );
        assert!(
            !code.contains("goto "),
            "{dialect:?} emitted a goto statement:\n{code}"
        );
    }

    // Verify exact parity between interp, opt + interp, emitted Rust, and compiled MSL/CUDA C++.
    let it = Interp::new(&m).unwrap();
    let opt_m = optimize(&m);
    let opt_it = Interp::new(&opt_m).unwrap();
    let mut expected = Vec::new();
    for x in 0u64..10 {
        let a = it
            .call(
                "nested_blocks",
                &mut [Value::Int(Int::U64, i128::from(x))],
                None,
            )
            .unwrap();
        let b = opt_it
            .call(
                "nested_blocks",
                &mut [Value::Int(Int::U64, i128::from(x))],
                None,
            )
            .unwrap();
        assert_eq!(a, b, "opt mismatch at x={x}");
        let Value::Int(Int::U64, v) = a else {
            panic!("expected u64");
        };
        expected.push(v as u64);
    }

    // Compare against emitted Rust compiled with rustc.
    let dir = scratch("hoisted-blocks");
    let emitted = emit_rust_with(
        &harness::probe(&m),
        &RustOptions {
            crate_attrs: false,
            ..RustOptions::default()
        },
    )
    .unwrap();
    let harness = format!(
        r#"#![allow(dead_code, unused_variables, unused_assignments, unreachable_code, unused_comparisons)]
mod m {{
{code}
}}
fn main() {{
    let vals: Vec<String> = (0u64..10).map(|x| m::nested_blocks(x).to_string()).collect();
    println!("{{}}", vals.join(","));
}}
"#,
        code = emitted.code
    );
    let rs_path = dir.join("nested.rs");
    let exe_path = dir.join("nested");
    std::fs::write(&rs_path, harness).unwrap();
    let rs_out = compile_and_run_rust(&rs_path, &exe_path);
    let want_line = expected
        .iter()
        .map(u64::to_string)
        .collect::<Vec<_>>()
        .join(",");
    assert_eq!(rs_out.trim(), want_line, "rust_emit parity");

    #[cfg(unix)]
    {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let host = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/host");
        let prelude: String = std::fs::read_to_string(root.join("crates/metal/msl/prelude.metal"))
            .expect("prelude")
            .lines()
            .filter(|l| {
                !l.starts_with("#include <metal_stdlib>") && !l.starts_with("using namespace")
            })
            .map(|l| format!("{l}\n"))
            .collect();
        let msl = emit(&harness::gpu(&m), Dialect::Msl).unwrap();
        let tu = format!(
            "#include <cstdio>\n#include \"{shim}\"\n#define WS_W 1\n{prelude}\n{msl}\n\
             int main() {{\n\
                 uint ws_trap = 0u;\n\
                 for (ulong x = 0; x < 10; x++) {{\n\
                     if (x > 0) std::printf(\",\");\n\
                     std::printf(\"%llu\", (unsigned long long)m_nested_blocks(x, ws_trap));\n\
                 }}\n\
                 std::printf(\"\\n\");\n\
                 return 0;\n\
             }}\n",
            shim = host.join("msl_shim.h").display(),
        );
        let cpp = dir.join("nested.cpp");
        let bin = dir.join("nested_msl");
        std::fs::write(&cpp, tu).unwrap();
        let cc = Command::new("c++")
            .args(["-std=c++17", "-O1", "-o"])
            .arg(&bin)
            .arg(&cpp)
            .output()
            .expect("spawn c++");
        assert!(
            cc.status.success(),
            "c++ failed:\n{}",
            String::from_utf8_lossy(&cc.stderr)
        );
        let run = Command::new(&bin).output().expect("run nested_msl");
        assert!(run.status.success());
        assert_eq!(
            String::from_utf8(run.stdout).unwrap().trim(),
            want_line,
            "MSL host parity"
        );
    }

    let _ = std::fs::remove_dir_all(&dir);
}

/// Names that mean something in one of the emitted languages, a switch on the smallest `i32`,
/// a comparison whose right side writes the left, and a liveness hook that calls another give
/// one value in the interpreter, in Rust and in both shader languages
#[cfg(unix)]
#[test]
fn clashing_names_and_evaluation_order_agree_in_every_language() {
    let u64_ty = Ty::Int(Int::U64);
    let state_ty = Ty::Array(Box::new(u64_ty.clone()), 1);
    let mut mb = ModuleBuilder::new(warpspec_lir::CheckCoverage::UNPRUNED);
    mb.set_init(1, vec![0], 1).set_check_deadlock(false);
    mb.add_abi_model_consts().unwrap();
    mb.add_bool_const("CHECK_DEADLOCK", false).unwrap();
    for (name, v) in [
        ("FAIL", 1000),
        ("ws_sink", 3),
        ("ws_v", 5),
        ("p", 7),
        ("j", 11),
    ] {
        mb.add_u64_const(name, v).unwrap();
    }
    mb.func("mixed", u64_ty.clone(), false, |fb| {
        let x = fb.param_typed::<u64>("static_cast", Pass::Value)?;
        let mut b = fb.body();
        let local = b.let_typed::<u64>("m_FAIL", x.get() + TypedVal::lit(10u64))?;
        let mut sum = local.get();
        for name in ["FAIL", "ws_sink", "ws_v", "p", "j"] {
            sum = sum + b.const_typed::<u64>(name)?;
        }
        let key = b.let_typed::<i32>(
            "key",
            x.get()
                .eq(TypedVal::lit(0u64))
                .select(TypedVal::lit(i32::MIN), TypedVal::lit(0i32)),
        )?;
        let chosen = b.expr_block(u64_ty.clone(), |eb, lbl| {
            eb.switch(key.get(), |sw| {
                sw.arm(&[i128::from(i32::MIN)], |a| {
                    a.exit_val(lbl, StagedVal::u64(100_000))
                })?;
                sw.default(|a| a.exit_val(lbl, StagedVal::u64(200_000)))
            })
        })?;
        let arm = TypedVal::<u64>::from_val(chosen)?;
        let one = |v| StagedVal::array(Ty::Int(Int::U64), vec![StagedVal::u64(v)]);
        let left = b.let_val("left", one(1)?)?;
        let right = b.expr_block(Ty::Array(Box::new(Ty::Int(Int::U64)), 1), |eb, lbl| {
            eb.assign(left.place(), one(2)?)?;
            eb.exit_val(lbl, one(2)?)
        })?;
        let same = b.let_val("same", left.get().eq(right)?)?;
        let same = TypedVal::<bool>::from_val(same.get())?;
        let written = TypedVal::<u64>::from_val(left.get().index(StagedVal::u64(0))?)?;
        b.ret(
            sum + arm
                + same.select(TypedVal::lit(1_000_000u64), TypedVal::lit(0u64))
                + written * TypedVal::lit(10_000_000u64),
        )
    })
    .unwrap();
    mb.func("successors", Ty::Int(Int::U32), true, |fb| {
        let _s = fb.param("s", state_ty.clone(), Pass::Ref)?;
        fb.body().ret(TypedVal::lit(0u32))
    })
    .unwrap();
    mb.func("invariants_hold", Ty::Int(Int::U32), false, |fb| {
        let _s = fb.param("s", state_ty.clone(), Pass::Ref)?;
        fb.body().ret(TypedVal::lit(0u32))
    })
    .unwrap();
    mb.func("fingerprint", u64_ty.clone(), false, |fb| {
        let s = fb.param("s", state_ty.clone(), Pass::Ref)?;
        let b = fb.body();
        let x = s.get().index(StagedVal::u64(0))?;
        let mixed = b.call("mixed", vec![StagedArg::value(x)])?;
        let mut b = b;
        b.ret(mixed)
    })
    .unwrap();
    let mut tables = BTreeMap::new();
    tables.insert(
        "atom_names".into(),
        Table::List(vec![Table::Str("odd".into()), Table::Str("never".into())]),
    );
    for name in ["fair", "init", "action", "checks", "solutions"] {
        tables.insert(name.into(), Table::List(vec![]));
    }
    mb.build_live(1, 1, tables, |lb| {
        lb.func("live_init", Ty::Int(Int::U32), |fb| {
            let s = fb.param("s", state_ty.clone(), Pass::Ref)?;
            let out = fb.param("out", state_ty.clone(), Pass::RefMut)?;
            let mut b = fb.body();
            let x = TypedVal::<u64>::from_val(s.get().index(StagedVal::u64(0))?)?;
            b.assign(
                out.place().index(StagedVal::u64(0))?,
                x % TypedVal::lit(2u64),
            )?;
            b.ret(TypedVal::lit(0u32))
        })?;
        lb.func("live_state", Ty::Int(Int::U32), |fb| {
            let s = fb.param("s", state_ty.clone(), Pass::Ref)?;
            let _init = fb.param_typed::<bool>("init", Pass::Value)?;
            let out = fb.param("out", state_ty.clone(), Pass::RefMut)?;
            let mut b = fb.body();
            let code = b.call(
                "live_init",
                vec![StagedArg::local_ref(&s), StagedArg::local_ref(&out)],
            )?;
            b.ret(code)
        })?;
        lb.func("live_step", Ty::Int(Int::U32), |fb| {
            let _s = fb.param("s", state_ty.clone(), Pass::Ref)?;
            let _t = fb.param("t", state_ty.clone(), Pass::Ref)?;
            let _real = fb.param_typed::<bool>("real", Pass::Value)?;
            let _out = fb.param("out", state_ty.clone(), Pass::RefMut)?;
            fb.body().ret(TypedVal::lit(0u32))
        })
    })
    .unwrap();
    let m = mb.finish().unwrap();

    let want = [20_101_036u64, 20_201_037, 20_201_038, 20_201_039];
    for module in [m.clone(), optimize(&m)] {
        let it = Interp::new(&module).unwrap();
        for (x, want) in want.iter().enumerate() {
            let state = Value::Array(vec![Value::Int(Int::U64, x as i128)]);
            assert_eq!(
                it.call("fingerprint", &mut [state], None).unwrap(),
                Value::Int(Int::U64, i128::from(*want)),
                "{x}"
            );
        }
    }

    let dir = scratch("clashing-names");
    let emitted = emit_rust_with(
        &harness::probe(&m),
        &RustOptions {
            crate_attrs: false,
            ..RustOptions::default()
        },
    )
    .unwrap();
    let source = format!(
        "#![allow(dead_code, unused_variables, non_upper_case_globals)]\nmod m {{\n{}\n}}\nfn main() {{\n    for x in 0u64..4 {{\n        println!(\"{{}}\", m::fingerprint(&[x]));\n    }}\n}}\n",
        emitted.code
    );
    let path = dir.join("names.rs");
    std::fs::write(&path, source).unwrap();
    let ran = compile_and_run_rust(&path, &dir.join("names"));
    assert_eq!(
        ran.lines().collect::<Vec<_>>(),
        want.map(|v| v.to_string()),
        "Rust"
    );

    for (d, key) in [
        (Dialect::Cuda, "ulong key = fingerprint(s);"),
        (
            Dialect::Msl,
            "ulong key = 0; if (!fingerprint(s, key)) return 1;",
        ),
    ] {
        let key = if d == Dialect::Cuda {
            key.replace("ulong", "unsigned long long")
        } else {
            key.into()
        };
        let source = format!(
            "{}\nint main() {{\n    for (unsigned x = 0; x < 4; x++) {{\n        State s{{}}; s[0] = x; {key}\n        State odd{{}}; if (live_state(s, false, odd) != 0u) return 2;\n        printf(\"%llu %llu\\n\", (unsigned long long)key, (unsigned long long)odd[0]);\n    }}\n}}\n",
            harness::host_source(&m, d)
        );
        let lines = harness::compile_and_run_cpp(&dir, &format!("names-{d:?}"), &source);
        let want: Vec<String> = want
            .iter()
            .enumerate()
            .map(|(x, v)| format!("{v} {}", x % 2))
            .collect();
        assert_eq!(lines, want, "{d:?}");
    }

    // what the kernels and the host would read differently is refused before any code is
    // written: an invariant check only liveness has, a flag that disagrees with the module, a
    // state of another width and a symmetry without its function
    let mut only_live = m.clone();
    let at = only_live
        .funcs
        .iter()
        .position(|f| f.name == "invariants_hold")
        .unwrap();
    let hook = only_live.funcs.remove(at);
    let Liveness::Lowered(live) = &mut only_live.live else {
        panic!("the module has liveness")
    };
    live.funcs.push(hook);
    let refused = match verify_probe(only_live) {
        Err(_) => true,
        Ok(m) => {
            Interp::new(&m).is_err()
                && GpuModule::try_from(m).is_ok_and(|m| emit(&m, Dialect::Cuda).is_err())
        }
    };
    assert!(refused, "a live function stood in for the safety check");

    let mut flag = m.clone();
    let deadlock = flag
        .consts
        .iter_mut()
        .find(|c| c.name == "CHECK_DEADLOCK")
        .expect("the flag's constant");
    deadlock.value = ConstVal::Bool(true);
    assert!(verify_probe(flag).map_or(true, |m| {
        emit_rust_with(&m, &RustOptions::default()).is_err()
    }));

    let mut orbit = m.clone();
    orbit.meta.symmetry = true;
    assert!(verify_probe(orbit).map_or(true, |m| {
        emit_rust_with(&m, &RustOptions::default()).is_err()
    }));

    let mut wide = ModuleBuilder::new(warpspec_lir::CheckCoverage::UNPRUNED);
    wide.set_init(1, vec![0], 1);
    let two = Ty::Array(Box::new(Ty::Int(Int::U64)), 2);
    let built = wide
        .func("successors", Ty::Int(Int::U32), true, |fb| {
            let _s = fb.param("s", state_ty.clone(), Pass::Ref)?;
            let mut b = fb.body();
            let t = b.let_val(
                "t",
                StagedVal::array(
                    Ty::Int(Int::U64),
                    vec![StagedVal::u64(0), StagedVal::u64(0)],
                )?,
            )?;
            assert_eq!(t.get().ty(), &two);
            b.sink_emit(t.get())?;
            b.ret(TypedVal::lit(0u32))
        })
        .map_err(|_| ())
        .and_then(|_| wide.finish().map_err(|_| ()))
        .and_then(|m| verify_probe(m).map_err(|_| ()));
    assert!(built.is_err(), "a two-word successor of a one-word state");
}

#[test]
fn direct_module_lowering_enforces_gpu_and_cpu_soundness_guards() {
    use warpspec_lir::gpu::Kind;
    use warpspec_lir::{lower_cpu_module, lower_module};

    let build_base = |checks: CheckCoverage| {
        let mut mb = ModuleBuilder::new(checks);
        mb.set_init(1, vec![0u64], 1);
        mb.set_check_deadlock(false);
        mb.add_abi_model_consts().unwrap();
        let state_ty = Ty::Array(Box::new(Ty::Int(Int::U64)), 1);
        mb.func(
            "enabled",
            Ty::Array(Box::new(Ty::Int(Int::U64)), 1),
            false,
            |fb| {
                let _s = fb.param("s", state_ty.clone(), Pass::Ref)?;
                fb.body().ret(StagedVal::array(
                    Ty::Int(Int::U64),
                    vec![StagedVal::u64(0)],
                )?)
            },
        )
        .unwrap();
        mb.func("build", Ty::Int(Int::U32), false, |fb| {
            let _s = fb.param("s", state_ty.clone(), Pass::Ref)?;
            let _t = fb.param("t", state_ty.clone(), Pass::RefMut)?;
            let _k = fb.param_typed::<u32>("k", Pass::Value)?;
            fb.body().ret(TypedVal::lit(warpspec_abi::DISABLED))
        })
        .unwrap();
        mb.func("successors", Ty::Int(Int::U32), true, |fb| {
            let _s = fb.param("s", state_ty.clone(), Pass::Ref)?;
            fb.body().ret(TypedVal::lit(0u32))
        })
        .unwrap();
        mb.func("invariants_hold", Ty::Int(Int::U32), false, |fb| {
            let _s = fb.param("s", state_ty.clone(), Pass::Ref)?;
            fb.body().ret(TypedVal::lit(0u32))
        })
        .unwrap();
        mb.func("fingerprint", Ty::Int(Int::U64), false, |fb| {
            let s = fb.param("s", state_ty.clone(), Pass::Ref)?;
            let cur = s.get().index(StagedVal::u64(0))?;
            fb.body().ret(cur)
        })
        .unwrap();
        mb.finish().unwrap()
    };

    // Valid module lowers directly to Metal, CUDA, and CPU without Rust re-parsing.
    let ok_mod = verify(build_base(CheckCoverage::UNPRUNED)).expect("a verdict module");
    for d in [Dialect::Msl, Dialect::Cuda] {
        let low = lower_module(ok_mod.clone(), "direct_ok", d).expect("direct GPU lower");
        assert_eq!(low.meta().name, "direct_ok");
        assert!(low.code().contains("traced_successors"));
    }
    let cpu = lower_cpu_module(ok_mod, "direct_ok").expect("direct CPU lower");
    assert_eq!(cpu.meta.name, "direct_ok");
    assert_eq!(cpu.meta.words, 1);

    // Soundness guard: a module that omits pruned checks never becomes a verdict module, the
    // only kind the CPU and GPU lowerings take, and its blocker says why
    let skipped = build_base(CheckCoverage::Incomplete(MissingChecks::Pruned));
    let err = verify(skipped.clone()).unwrap_err();
    assert_eq!(err, VerifyError::DroppedPrunedChecks);
    assert_eq!(warpspec_lir::Blocker::from(err).kind, Kind::PrunedChecks);
    // a probe may omit them, and lowers for the GPU only through the probe entry point
    let probe = verify_probe(skipped).expect("a probe module");
    for d in [Dialect::Msl, Dialect::Cuda] {
        let low =
            warpspec_lir::lower_module_skipping_pruned_checks(probe.clone(), "direct_skipped", d)
                .expect("a probe lowering");
        assert_eq!(low.meta().name, "direct_skipped");
    }

    // Soundness guard: the CPU lowering's width check refuses states wider than MAX_WORDS.
    let err = warpspec_lir::cpu::check_width(warpspec_lir::cpu::MAX_WORDS + 1).unwrap_err();
    assert_eq!(err.kind, Kind::Capacity);
}

#[test]
fn c_emitter_handles_nested_array_index_blocks_and_unit_expr_block_exits() {
    use warpspec_lir::ir::{Block, Expr, ExprKind, Label, Stmt};

    // the first index captures k before the second index writes it
    let mut mb = ModuleBuilder::new(CheckCoverage::UNPRUNED);
    mb.set_init(1, vec![0u64], 1);
    mb.set_check_deadlock(false);
    mb.add_abi_model_consts().unwrap();
    let grid_ty = Ty::Array(
        Box::new(Ty::Array(
            Box::new(Ty::Array(Box::new(Ty::Int(Int::U64)), 1)),
            2,
        )),
        2,
    );
    mb.add_const(
        "GRID",
        grid_ty,
        ConstVal::Array(vec![
            ConstVal::Array(vec![
                ConstVal::Array(vec![ConstVal::Int(11)]),
                ConstVal::Array(vec![ConstVal::Int(12)]),
            ]),
            ConstVal::Array(vec![
                ConstVal::Array(vec![ConstVal::Int(21)]),
                ConstVal::Array(vec![ConstVal::Int(22)]),
            ]),
        ]),
    )
    .unwrap();
    let state_ty = Ty::Array(Box::new(Ty::Int(Int::U64)), 1);
    mb.func("clash_idx", Ty::Int(Int::U64), false, |fb| {
        let mut b = fb.body();
        let k = b.let_typed::<u64>("k", TypedVal::lit(0u64))?;
        let grid = b.const_val("GRID")?;
        let row = grid.index(k.get().into())?;
        let col_idx = b.expr_block(Ty::Int(Int::U64), |eb, lbl| {
            eb.assign_typed(&k, TypedVal::lit(1u64))?;
            eb.exit_val(lbl, TypedVal::lit(0u64))
        })?;
        let cell = row.index(col_idx)?.index(StagedVal::u64(0))?;
        b.ret(cell)
    })
    .unwrap();
    mb.func("successors", Ty::Int(Int::U32), true, |fb| {
        let _s = fb.param("s", state_ty.clone(), Pass::Ref)?;
        fb.body().ret(TypedVal::lit(0u32))
    })
    .unwrap();
    mb.func("invariants_hold", Ty::Int(Int::U32), false, |fb| {
        let _s = fb.param("s", state_ty.clone(), Pass::Ref)?;
        fb.body().ret(TypedVal::lit(0u32))
    })
    .unwrap();
    mb.func("fingerprint", Ty::Int(Int::U64), false, |fb| {
        let s = fb.param("s", state_ty.clone(), Pass::Ref)?;
        let cur = s.get().index(StagedVal::u64(0))?;
        fb.body().ret(cur)
    })
    .unwrap();
    let clash_mod = mb.finish().unwrap();
    let it = Interp::new(&clash_mod).unwrap();
    assert_eq!(
        it.call("clash_idx", &mut [], None),
        Ok(Value::Int(Int::U64, 11))
    );
    for d in [Dialect::Msl, Dialect::Cuda] {
        let code = emit(&harness::gpu(&clash_mod), d).expect("ordered indices");
        assert!(code.contains("m_GRID[ws_op"), "{d:?}: {code}");
    }

    // 2. Non-clashing nested array indexing with a block index + unit-typed ExprKind::Block
    //    exiting with a `void` call must emit cleanly in MSL and CUDA C++ and match `interp`.
    let mut mb2 = ModuleBuilder::new(CheckCoverage::UNPRUNED);
    mb2.set_init(1, vec![0u64], 1);
    mb2.set_check_deadlock(false);
    mb2.add_abi_model_consts().unwrap();
    mb2.add_const(
        "GRID",
        Ty::Array(
            Box::new(Ty::Array(
                Box::new(Ty::Array(Box::new(Ty::Int(Int::U64)), 1)),
                2,
            )),
            2,
        ),
        ConstVal::Array(vec![
            ConstVal::Array(vec![
                ConstVal::Array(vec![ConstVal::Int(11)]),
                ConstVal::Array(vec![ConstVal::Int(12)]),
            ]),
            ConstVal::Array(vec![
                ConstVal::Array(vec![ConstVal::Int(21)]),
                ConstVal::Array(vec![ConstVal::Int(22)]),
            ]),
        ]),
    )
    .unwrap();
    mb2.func("bump", Ty::Unit, false, |fb| {
        let p = fb.param_typed::<u64>("p", Pass::RefMut)?;
        let mut b = fb.body();
        b.assign_typed(&p, p.get() + TypedVal::lit(5u64))?;
        b.ret_unit()
    })
    .unwrap();
    mb2.func("nonclash_and_unit_exit", Ty::Int(Int::U64), false, |fb| {
        let a = fb.param_typed::<u64>("a", Pass::Value)?;
        let mut b = fb.body();
        let acc = b.let_typed::<u64>("acc", TypedVal::lit(0u64))?;
        let grid = b.const_val("GRID")?;
        let row = grid.index((a.get() % TypedVal::lit(2u64)).into())?;
        let col_idx = b.expr_block(Ty::Int(Int::U64), |eb, lbl| {
            eb.assign_typed(&acc, acc.get() + TypedVal::lit(1u64))?;
            eb.exit_val(lbl, (a.get() >> TypedVal::lit(1u32)) % TypedVal::lit(2u64))
        })?;
        let cell = b.let_typed::<u64>(
            "cell",
            TypedVal::from_val(row.index(col_idx)?.index(StagedVal::u64(0))?)?,
        )?;
        b.ret(cell.get() + acc.get())
    })
    .unwrap();
    mb2.func("successors", Ty::Int(Int::U32), true, |fb| {
        let _s = fb.param("s", state_ty.clone(), Pass::Ref)?;
        fb.body().ret(TypedVal::lit(0u32))
    })
    .unwrap();
    mb2.func("invariants_hold", Ty::Int(Int::U32), false, |fb| {
        let _s = fb.param("s", state_ty.clone(), Pass::Ref)?;
        fb.body().ret(TypedVal::lit(0u32))
    })
    .unwrap();
    mb2.func("fingerprint", Ty::Int(Int::U64), false, |fb| {
        let s = fb.param("s", state_ty.clone(), Pass::Ref)?;
        let cur = s.get().index(StagedVal::u64(0))?;
        fb.body().ret(cur)
    })
    .unwrap();
    let mut ok_mod = mb2.finish().unwrap();
    // Inject a Unit-typed ExprKind::Block exiting with `Stmt::Exit { value: Some(bump(&mut acc)) }`.
    let f = ok_mod
        .funcs
        .iter_mut()
        .find(|f| f.name == "nonclash_and_unit_exit")
        .unwrap();
    let acc_local =
        warpspec_lir::ir::Local(f.locals.iter().position(|l| l.name == "acc").unwrap() as u32);
    // a hand-built label is declared like one the builder allocates, so the module verifies
    let unit_label = Label(f.labels);
    f.labels += 1;
    let unit_blk = Expr {
        ty: Ty::Unit,
        kind: ExprKind::Block {
            label: unit_label,
            body: Block {
                stmts: vec![Stmt::Exit {
                    label: unit_label,
                    value: Some(Expr {
                        ty: Ty::Unit,
                        kind: ExprKind::Call {
                            func: "bump".into(),
                            args: vec![warpspec_lir::ir::Arg::Place(
                                warpspec_lir::ir::Place::Local(acc_local),
                            )],
                            sink: false,
                        },
                    }),
                }],
            },
        },
    };
    let ret_stmt = f.body.stmts.pop().unwrap();
    f.body.stmts.push(Stmt::Expr(unit_blk));
    f.body.stmts.push(ret_stmt);

    // Also verify `return <unit ExprKind::Block>` emits cleanly in both MSL and CUDA C++.
    let bump_fn = ok_mod.funcs.iter_mut().find(|f| f.name == "bump").unwrap();
    let p_local = warpspec_lir::ir::Local(0);
    let bump_label = Label(bump_fn.labels);
    bump_fn.labels += 1;
    let bump_return_blk = Expr {
        ty: Ty::Unit,
        kind: ExprKind::Block {
            label: bump_label,
            body: Block {
                stmts: vec![
                    Stmt::Assign {
                        place: warpspec_lir::ir::Place::Local(p_local),
                        value: Expr {
                            ty: Ty::Int(Int::U64),
                            kind: ExprKind::Binary(
                                warpspec_lir::ir::BinOp::Add,
                                Box::new(Expr {
                                    ty: Ty::Int(Int::U64),
                                    kind: ExprKind::Local(p_local),
                                }),
                                Box::new(Expr {
                                    ty: Ty::Int(Int::U64),
                                    kind: ExprKind::Int(5),
                                }),
                            ),
                        },
                    },
                    Stmt::Exit {
                        label: bump_label,
                        value: Some(Expr {
                            ty: Ty::Unit,
                            kind: ExprKind::Tuple(vec![]),
                        }),
                    },
                ],
            },
        },
    };
    bump_fn.body.stmts = vec![Stmt::Return(Some(bump_return_blk))];

    let it = Interp::new(&ok_mod).unwrap();
    for a in 0u64..4 {
        let v = it
            .call(
                "nonclash_and_unit_exit",
                &mut [Value::Int(Int::U64, i128::from(a))],
                None,
            )
            .unwrap();
        let expected_cell = match (a % 2, (a >> 1) % 2) {
            (0, 0) => 11,
            (0, 1) => 12,
            (1, 0) => 21,
            _ => 22,
        };
        assert_eq!(v, Value::Int(Int::U64, expected_cell + 1 + 5));
    }
    for d in [Dialect::Msl, Dialect::Cuda] {
        let code = emit(&harness::gpu(&ok_mod), d).expect("emit succeeds");
        assert!(!code.contains("[&]"), "{d:?} emitted lambda:\n{code}");
        let call = match d {
            Dialect::Msl => "m_bump(acc, ws_trap);",
            Dialect::Cuda => "m_bump(acc);",
        };
        assert!(code.contains(call), "{d:?} missed unit exit call:\n{code}");
    }
}

#[test]
fn wire_preserves_one_initial_stop_and_rejects_conflicts() {
    use warpspec_lir::{ir::InitStop, wire};

    for stop in [
        None,
        Some(InitStop::View),
        Some(InitStop::eval("eval").unwrap()),
        Some(InitStop::constraint("constraint").unwrap()),
    ] {
        let mut builder = ModuleBuilder::new(CheckCoverage::UNPRUNED);
        builder.set_init(1, vec![0], 1);
        builder.meta_mut().view = true;
        builder.meta_mut().init_stop = stop.clone();
        builder
            .add_bool_const("INIT_ERROR", stop == Some(InitStop::View))
            .unwrap();
        let module = builder.finish().unwrap();
        let text = wire::to_string(&module, "model").unwrap();
        assert_eq!(wire::from_str(&text, "model").unwrap().meta.init_stop, stop);
        let mut input: serde_json::Value = serde_json::from_str(&text).unwrap();
        input["meta"]["view_init_error"] = true.into();
        input["meta"]["init_error"] = "eval".into();
        assert!(wire::from_str(&input.to_string(), "model").is_err());
        let mut input: serde_json::Value = serde_json::from_str(&text).unwrap();
        input["meta"]["init_stop"] = serde_json::json!({"Eval":"a","Constraint":"b"});
        assert!(wire::from_str(&input.to_string(), "model").is_err());
        input["meta"]["init_stop"] = if stop == Some(InitStop::View) {
            serde_json::Value::Null
        } else {
            "View".into()
        };
        assert!(wire::from_str(&input.to_string(), "model").is_err());
    }
}
