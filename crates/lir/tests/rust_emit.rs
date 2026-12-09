//! Round-trip and differential parity tests for `warpspec_lir::rust_emit`:
//!
//! 1. Every checked-in model in `model/gen/` lowers -> emits Rust -> compiles warning-free
//!    under `rustc --edition 2024 -D warnings -C overflow-checks=on`, and round-trips back
//!    through `warpspec_lir::lower`.
//! 2. Full BFS execution of emitted Rust matches TLC's exact distinct/generated/depth counts.
//! 3. Liveness (`pub mod live`) and pruned-state checks (`lower_checking_pruned`) match
//!    `warpspec_lir::interp` bit-for-bit.
//! 4. Host (`rt::*`), arena (`gm::*`), and visitor (`HostFn::is_visit`) calls record typed
//!    `EmittedFeatures` and compile cleanly under `-D warnings`.
//! 5. Hostile text, Rust 2024 keyword locals, 1-tuples, nested tuple projections, and wide
//!    (>12-arity) tuple comparisons compile under `-D warnings` and match `interp`.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::Command;

use warpspec_lir::build::{ModuleBuilder, StagedVal};
use warpspec_lir::interp::{self, Interp, Value};
use warpspec_lir::ir::{ArenaFn, BinOp, HostFn, Int, Liveness, Pass, Ty};
use warpspec_lir::rust::lower_checking_pruned;
use warpspec_lir::{RustOptions, emit_rust, emit_rust_with, lower};

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn model_src(name: &str) -> String {
    std::fs::read_to_string(root().join(format!("model/gen/{name}.rs"))).expect("read model")
}

fn scratch(name: &str) -> PathBuf {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!("rust-emit-{name}"));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("create scratch dir");
    dir
}

fn rustc_bin() -> String {
    std::env::var("RUSTC").unwrap_or_else(|_| "rustc".into())
}

fn compile_lib(src_path: &Path, out_path: &Path, extra_args: &[&str]) -> Result<(), String> {
    let out = Command::new(rustc_bin())
        .args(["--edition", "2024", "--crate-type", "lib", "-D", "warnings"])
        .args(extra_args)
        .arg("-o")
        .arg(out_path)
        .arg(src_path)
        .output()
        .map_err(|e| format!("spawn rustc: {e}"))?;
    if !out.status.success() {
        return Err(String::from_utf8_lossy(&out.stderr).into_owned());
    }
    Ok(())
}

fn compile_and_run_bin(src_path: &Path, exe_path: &Path, extra_args: &[&str]) -> String {
    let out = Command::new(rustc_bin())
        .args(["--edition", "2024", "-D", "warnings"])
        .args(extra_args)
        .arg("-o")
        .arg(exe_path)
        .arg(src_path)
        .output()
        .expect("spawn rustc");
    assert!(
        out.status.success(),
        "rustc failed on {}:\n{}",
        src_path.display(),
        String::from_utf8_lossy(&out.stderr)
    );
    let run = Command::new(exe_path)
        .output()
        .expect("run compiled binary");
    assert!(
        run.status.success(),
        "binary {} failed ({}):\n{}",
        exe_path.display(),
        run.status,
        String::from_utf8_lossy(&run.stderr)
    );
    String::from_utf8(run.stdout).expect("utf-8 stdout")
}

#[test]
fn every_checked_in_model_emits_warning_free_rust_and_round_trips() {
    let mut names: Vec<String> = std::fs::read_dir(root().join("model/gen"))
        .expect("model/gen")
        .filter_map(|e| Some(e.ok()?.path().file_stem()?.to_string_lossy().into_owned()))
        .collect();
    names.sort();
    assert!(names.len() >= 30, "{names:?}");

    let dir = scratch("all-models");
    let failures: Vec<String> = std::thread::scope(|s| {
        let handles: Vec<_> = names
            .iter()
            .map(|name| {
                let dir = &dir;
                s.spawn(move || -> Option<String> {
                    let src = model_src(name);
                    let mut m = match lower(&src) {
                        Ok(m) => m,
                        Err(e) => return Some(format!("{name}: initial lower failed: {e}")),
                    };
                    if m.meta.pruned_checks {
                        // Default emission must refuse skipped pruned-state checks so a pruned
                        // invariant failure can never silently become a pass.
                        if emit_rust(&m).is_ok() {
                            return Some(format!(
                                "{name}: emit_rust must refuse pruned_checks=true, pruned_lowered=false"
                            ));
                        }
                        m = match lower_checking_pruned(&src) {
                            Ok(m) => m,
                            Err(e) => {
                                return Some(format!("{name}: lower_checking_pruned failed: {e}"));
                            }
                        };
                    }
                    let opts = RustOptions {
                        // Some checked-in pruned models have trace decoders outside the subset.
                        emit_pruned_trace: matches!(m.pruned_trace, Some(Ok(_))),
                        ..RustOptions::default()
                    };
                    let emitted = match emit_rust_with(&m, &opts) {
                        Ok(e) => e,
                        Err(e) => return Some(format!("{name}: emit_rust failed: {e}")),
                    };
                    if !emitted.features.uses_sink {
                        return Some(format!("{name}: expected uses_sink=true"));
                    }
                    if emitted.features.widest_int < m.widest_int() {
                        return Some(format!(
                            "{name}: widest_int underreported: {} vs {}",
                            emitted.features.widest_int,
                            m.widest_int()
                        ));
                    }
                    let expected_live = matches!(m.live, Liveness::Lowered(_));
                    if emitted.features.uses_live != expected_live {
                        return Some(format!(
                            "{name}: uses_live mismatch: {} vs {expected_live}",
                            emitted.features.uses_live
                        ));
                    }

                    // Compile under `-D warnings` with overflow checks ON to verify zero
                    // warnings and valid Rust 2024 syntax/types.
                    let rs_path = dir.join(format!("{name}.rs"));
                    let rlib_path = dir.join(format!("lib{name}.rlib"));
                    std::fs::write(&rs_path, &emitted.code).unwrap();
                    if let Err(err) =
                        compile_lib(&rs_path, &rlib_path, &["-C", "overflow-checks=on"])
                    {
                        return Some(format!("{name}: rustc -D warnings failed:\n{err}"));
                    }

                    // Round-trip back through `warpspec_lir::lower` / `lower_checking_pruned`
                    // and confirm metadata parity.
                    let rt = if m.meta.pruned_lowered {
                        lower_checking_pruned(&emitted.code)
                    } else {
                        lower(&emitted.code)
                    };
                    let rt = match rt {
                        Ok(rt) => rt,
                        Err(e) => {
                            return Some(format!("{name}: round-trip lower failed: {e}"));
                        }
                    };
                    if rt.meta.words != m.meta.words
                        || rt.meta.init != m.meta.init
                        || rt.meta.init_generated != m.meta.init_generated
                        || rt.meta.check_deadlock != m.meta.check_deadlock
                        || rt.meta.invariant_names != m.meta.invariant_names
                        || rt.meta.inv_eval_error != m.meta.inv_eval_error
                        || rt.meta.inv_overflow != m.meta.inv_overflow
                    {
                        return Some(format!("{name}: round-trip metadata mismatch"));
                    }
                    None
                })
            })
            .collect();
        handles
            .into_iter()
            .filter_map(|h| h.join().unwrap())
            .collect()
    });
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn emitted_rust_bfs_searches_to_tlc_counts() {
    let dir = scratch("bfs");
    let driver = r#"
mod model {
@MODEL@
}

use std::collections::{HashSet, VecDeque};

struct Collect {
    out: Vec<model::State>,
    generated: u64,
    overflow: bool,
}

impl model::Sink for Collect {
    fn generated(&mut self) {
        self.generated += 1;
    }
    fn emit(&mut self, s: &model::State) {
        self.out.push(*s);
    }
    fn overflow(&mut self) {
        self.overflow = true;
    }
    fn pruned(&mut self, _code: u32) {}
}

fn main() {
    let mut seen: HashSet<u64> = HashSet::new();
    let mut cur: Vec<model::State> = Vec::new();
    for s in &model::INIT {
        let fp = model::fingerprint(s);
        if seen.insert(fp) {
            assert_eq!(model::invariants_hold(s), 0, "init invariant failed");
            cur.push(*s);
        }
    }
    let mut generated = model::INIT_GENERATED;
    let mut depth: u64 = u64::from(!cur.is_empty());
    let mut queue: VecDeque<Vec<model::State>> = VecDeque::new();
    queue.push_back(cur);
    while let Some(level) = queue.pop_front() {
        let mut next = Vec::new();
        for s in &level {
            let mut k = Collect {
                out: Vec::new(),
                generated: 0,
                overflow: false,
            };
            let _ = model::successors(s, &mut k);
            assert!(!k.overflow, "unexpected overflow");
            generated += k.generated;
            for t in k.out {
                let fp = model::fingerprint(&t);
                if seen.insert(fp) {
                    assert_eq!(model::invariants_hold(&t), 0, "invariant failed");
                    next.push(t);
                }
            }
        }
        if !next.is_empty() {
            depth += 1;
            queue.push_back(next);
        }
    }
    println!("{} {} {}", seen.len(), generated, depth);
}
"#;

    for (name, want, flags) in [
        (
            "ewd998big_n2",
            "16354 83308 35",
            &["-C", "opt-level=1", "-C", "overflow-checks=on"][..],
        ),
        (
            "lm_c6",
            "724274 2729079 61",
            &["-C", "opt-level=2", "-C", "overflow-checks=off"][..],
        ),
    ] {
        let src = model_src(name);
        let mut m = lower(&src).expect("lower");
        if m.meta.pruned_checks {
            m = lower_checking_pruned(&src).expect("lower_checking_pruned");
        }
        let emitted = emit_rust_with(
            &m,
            &RustOptions {
                crate_attrs: false,
                emit_pruned_trace: false,
                ..RustOptions::default()
            },
        )
        .expect("emit_rust");
        let indented: String = emitted
            .code
            .lines()
            .map(|l| {
                if l.is_empty() {
                    "\n".to_string()
                } else {
                    format!("    {l}\n")
                }
            })
            .collect();
        let src = format!(
            "#![allow(dead_code, unused_variables, unused_assignments, unreachable_code, unused_comparisons)]\n{}",
            driver.replace("@MODEL@", &indented)
        );
        let rs_path = dir.join(format!("{name}.rs"));
        let exe_path = dir.join(name);
        std::fs::write(&rs_path, src).unwrap();
        let stdout = compile_and_run_bin(&rs_path, &exe_path, flags);
        assert_eq!(stdout.trim(), want, "{name}");
    }
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn emitted_rust_liveness_matches_interp() {
    let m = lower(&model_src("live_counter")).expect("lower live_counter");
    let Liveness::Lowered(live) = &m.live else {
        panic!("expected live_counter to have lowered liveness");
    };
    let sw = live.state_words();
    let ew = live.step_words();
    let it = Interp::new(&m).expect("interp");

    let w = m.meta.words as usize;
    let init_state: Vec<u64> = m.meta.init[..w].to_vec();
    let mk_state = |ws: &[u64]| {
        Value::Array(
            ws.iter()
                .map(|&x| Value::Int(Int::U64, i128::from(x)))
                .collect(),
        )
    };
    let zeros = |n: u64| Value::Array((0..n).map(|_| Value::Int(Int::U64, 0)).collect());

    // Collect first successor via interp.
    #[derive(Default)]
    struct First(Option<Vec<u64>>);
    impl interp::Sink for First {
        fn generated(&mut self) {}
        fn overflow(&mut self) {}
        fn emit(&mut self, state: Value) {
            if self.0.is_none()
                && let Value::Array(ws) = state
            {
                self.0 = Some(ws.iter().map(|v| v.bits().unwrap() as u64).collect());
            }
        }
        fn pruned(&mut self, _: u32) {}
    }
    let mut sink = First::default();
    it.call("successors", &mut [mk_state(&init_state)], Some(&mut sink))
        .unwrap();
    let next_state = sink.0.expect("live_counter has a successor");

    // Expected from interp.
    let mut st_args = [mk_state(&init_state), Value::Bool(true), zeros(sw)];
    let want_st_rc = it
        .call("live_state", &mut st_args, None)
        .unwrap()
        .bits()
        .unwrap() as u32;
    let Value::Array(want_st_bits) = &st_args[2] else {
        unreachable!()
    };
    let want_st_word = want_st_bits[0].bits().unwrap() as u64;

    let mut step_args = [
        mk_state(&init_state),
        mk_state(&next_state),
        Value::Bool(true),
        zeros(ew),
    ];
    let want_step_rc = it
        .call("live_step", &mut step_args, None)
        .unwrap()
        .bits()
        .unwrap() as u32;
    let Value::Array(want_step_bits) = &step_args[3] else {
        unreachable!()
    };
    let want_step_word = want_step_bits[0].bits().unwrap() as u64;

    // Emit and compile Rust, then compare.
    let emitted = emit_rust_with(
        &m,
        &RustOptions {
            crate_attrs: false,
            ..RustOptions::default()
        },
    )
    .expect("emit_rust");
    assert!(emitted.features.uses_live);

    let dir = scratch("liveness");
    let rs = format!(
        "#![allow(dead_code, unused_variables, unused_assignments, unreachable_code, unused_comparisons)]\nmod m {{\n{}\n}}\nfn main() {{\n    let s: m::State = {:?};\n    let t: m::State = {:?};\n    let mut sb = [0u64; {sw}];\n    let src = m::live::state(&s, true, &mut sb);\n    let mut eb = [0u64; {ew}];\n    let erc = m::live::step(&s, &t, true, &mut eb);\n    println!(\"{{src}} {{}} {{erc}} {{}}\", sb[0], eb[0]);\n}}\n",
        emitted.code, init_state, next_state
    );
    let rs_path = dir.join("live.rs");
    let exe_path = dir.join("live");
    std::fs::write(&rs_path, rs).unwrap();
    let stdout = compile_and_run_bin(&rs_path, &exe_path, &["-C", "overflow-checks=on"]);
    assert_eq!(
        stdout.trim(),
        format!("{want_st_rc} {want_st_word} {want_step_rc} {want_step_word}")
    );
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn emitted_rust_pruned_checks_match_interp() {
    let dir = scratch("pruned");
    for name in ["trace_pruned", "trace_pruned_init", "lm_c6"] {
        let m = lower_checking_pruned(&model_src(name)).expect("lower_checking_pruned");
        let it = Interp::new(&m).expect("interp");
        let w = m.meta.words as usize;

        #[derive(Default)]
        struct Rec {
            generated: u64,
            emitted: usize,
            pruned: Vec<u32>,
        }
        impl interp::Sink for Rec {
            fn generated(&mut self) {
                self.generated += 1;
            }
            fn overflow(&mut self) {}
            fn emit(&mut self, _: Value) {
                self.emitted += 1;
            }
            fn pruned(&mut self, code: u32) {
                self.pruned.push(code);
            }
        }
        let mut rec = Rec::default();
        if let Some(first) = m.meta.init.chunks(w).next() {
            let s = Value::Array(
                first
                    .iter()
                    .map(|&x| Value::Int(Int::U64, i128::from(x)))
                    .collect(),
            );
            it.call("successors", &mut [s], Some(&mut rec)).unwrap();
        }

        let emitted = emit_rust_with(
            &m,
            &RustOptions {
                crate_attrs: false,
                ..RustOptions::default()
            },
        )
        .expect("emit_rust");

        let rs = format!(
            r#"#![allow(dead_code, unused_variables, unused_assignments, unreachable_code, unused_comparisons)]
mod m {{
{code}
}}
struct Rec {{ generated: u64, emitted: usize, pruned: Vec<u32> }}
impl m::Sink for Rec {{
    fn generated(&mut self) {{ self.generated += 1; }}
    fn emit(&mut self, _: &m::State) {{ self.emitted += 1; }}
    fn overflow(&mut self) {{}}
    fn pruned(&mut self, code: u32) {{ self.pruned.push(code); }}
}}
fn main() {{
    let mut rec = Rec {{ generated: 0, emitted: 0, pruned: Vec::new() }};
    if let Some(first) = m::INIT.first() {{
        let _ = m::successors(first, &mut rec);
    }}
    println!("{{}} {{}} {{:?}}", rec.generated, rec.emitted, rec.pruned);
}}
"#,
            code = emitted.code
        );
        let rs_path = dir.join(format!("{name}.rs"));
        let exe_path = dir.join(name);
        std::fs::write(&rs_path, rs).unwrap();
        let stdout = compile_and_run_bin(&rs_path, &exe_path, &["-C", "overflow-checks=on"]);
        assert_eq!(
            stdout.trim(),
            format!("{} {} {:?}", rec.generated, rec.emitted, rec.pruned),
            "{name}"
        );
    }
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn emitted_rust_host_arena_visitor_and_features() {
    let mut mb = ModuleBuilder::new();
    mb.func("exercise_ext", Ty::Int(Int::I64), false, |fb| {
        let x = fb.param_typed::<i64>("x", Pass::Value)?;
        let mut b = fb.body();
        let lvl = b.let_val("lvl", StagedVal::host(HostFn::Level, vec![])?)?;
        let tok = b.let_val(
            "tok",
            StagedVal::host(
                HostFn::PrBegin,
                vec![StagedVal::bool(true), StagedVal::u64(1)],
            )?,
        )?;
        let tok2 = b.let_val(
            "tok2",
            StagedVal::host(
                HostFn::PrInt,
                vec![tok.get(), StagedVal::bool(true), x.get().into_val()],
            )?,
        )?;
        let _ = b.let_val(
            "end",
            StagedVal::host(HostFn::PrEnd, vec![tok2.get(), StagedVal::bool(true)])?,
        )?;
        let h_bool = b.let_val(
            "hb",
            StagedVal::arena(ArenaFn::Boolean, vec![StagedVal::bool(true)])?,
        )?;
        let h_int = b.let_val(
            "hi",
            StagedVal::arena(ArenaFn::Int, vec![x.get().into_val()])?,
        )?;
        let eq_res = b.let_val(
            "eqr",
            StagedVal::arena(ArenaFn::Eq, vec![h_bool.get(), h_int.get().field(0)?])?,
        )?;
        b.host_stmt(HostFn::VisitInt, vec![x.get().into_val()])?;
        b.host_stmt(HostFn::VisitBool, vec![eq_res.get().field(0)?])?;
        let sum = lvl.get().wrapping_add(x.get().into_val())?;
        b.ret(sum)
    })
    .unwrap();
    let m = mb.finish().unwrap();

    // Without visit_module, visitor calls are cleanly rejected.
    assert!(emit_rust(&m).is_err());

    let opts = RustOptions {
        crate_attrs: false,
        visit_module: Some("visit".into()),
        ..RustOptions::default()
    };
    let emitted = emit_rust_with(&m, &opts).expect("emit with visit_module");
    assert!(!emitted.features.uses_sink);
    assert!(!emitted.features.uses_live);
    assert_eq!(emitted.features.widest_int, 64);
    assert_eq!(
        emitted.features.host_fns,
        BTreeSet::from([HostFn::Level, HostFn::PrBegin, HostFn::PrInt, HostFn::PrEnd])
    );
    assert_eq!(
        emitted.features.arena_fns,
        BTreeSet::from([ArenaFn::Boolean, ArenaFn::Int, ArenaFn::Eq])
    );
    assert_eq!(
        emitted.features.visit_fns,
        BTreeSet::from([HostFn::VisitInt, HostFn::VisitBool])
    );

    // Compile and run against mock runtime/arena/visitor modules under `-D warnings`.
    let dir = scratch("ext");
    let harness = format!(
        r#"#![allow(dead_code, unused_variables, unused_assignments, unreachable_code, unused_comparisons)]
mod rt {{
    pub fn level() -> i64 {{ 7 }}
    pub fn pr_begin(_on: bool, fx: u64) -> u64 {{ fx + 10 }}
    pub fn pr_int(tok: u64, _on: bool, v: i64) -> u64 {{ tok.wrapping_add(v as u64) }}
    pub fn pr_end(tok: u64, _on: bool) -> u64 {{ tok }}
}}
mod gm {{
    pub fn boolean(b: bool) -> u32 {{ u32::from(b) }}
    pub fn int(i: i64) -> (u32, bool) {{ (i as u32, true) }}
    pub fn eq(a: u32, b: u32) -> (bool, bool) {{ (a == b, true) }}
}}
mod visit {{
    pub fn visit_int(_v: i64) {{}}
    pub fn visit_bool(_v: bool) {{}}
}}
{code}
fn main() {{
    println!("{{}}", self::exercise_ext(35));
}}
"#,
        code = emitted.code
    );
    let rs_path = dir.join("ext.rs");
    let exe_path = dir.join("ext");
    std::fs::write(&rs_path, harness).unwrap();
    let stdout = compile_and_run_bin(&rs_path, &exe_path, &["-C", "overflow-checks=on"]);
    assert_eq!(stdout.trim(), "42");
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn emitted_rust_handles_hostile_strings_keywords_and_wide_tuples() {
    let mut mb = ModuleBuilder::new();
    mb.set_init(1, vec![0], 1)
        .set_check_deadlock(false)
        .set_invariants(
            vec![
                "Inv\"quote\\slash\nline\t\r\0*/unicode_λ".into(),
                "Plain".into(),
            ],
            false,
        );
    mb.meta_mut().init_error = "bad \"init\" \\ \n text".into();
    mb.meta_mut().init_constraint_error = "bad 'constraint' \t \0".into();

    // 1-tuple, nested tuple `.0.1`, Rust 2024 keyword locals (`gen`, `match`, `ws_sink`),
    // and 14-field wide tuple comparison (>12 std trait limit).
    let wide_ty = Ty::Tuple(vec![Ty::Int(Int::U32); 14]);
    mb.func("tricky", Ty::Int(Int::U32), false, |fb| {
        let k_gen = fb.param_typed::<u32>("gen", Pass::Value)?;
        let k_match = fb.param_typed::<u32>("match", Pass::Value)?;
        let k_sink = fb.param_typed::<u32>("ws_sink", Pass::Value)?;
        let mut b = fb.body();
        let single = b.let_val("one", StagedVal::tuple(vec![k_gen.get().into_val()]))?;
        let nested = b.let_val(
            "nested",
            StagedVal::tuple(vec![
                StagedVal::tuple(vec![k_gen.get().into_val(), k_match.get().into_val()]),
                k_sink.get().into_val(),
            ]),
        )?;
        let n01 = nested.get().field(0)?.field(1)?;
        let s0 = single.get().field(0)?;

        let mut fields_a = Vec::new();
        let mut fields_b = Vec::new();
        for i in 0..14u32 {
            fields_a.push(StagedVal::u32(i));
            fields_b.push(if i == 13 {
                k_sink.get().into_val()
            } else {
                StagedVal::u32(i)
            });
        }
        let wa = b.let_val("wa", StagedVal::tuple(fields_a))?;
        let wb = b.let_val("wb", StagedVal::tuple(fields_b))?;
        assert_eq!(wa.ty(), &wide_ty);
        let eq = wa.get().binary(BinOp::Eq, wb.get())?.cast(Int::U32)?;
        let lt = wa.get().binary(BinOp::Lt, wb.get())?.cast(Int::U32)?;
        let ge = wa.get().binary(BinOp::Ge, wb.get())?.cast(Int::U32)?;
        let out = s0
            .wrapping_add(n01)?
            .wrapping_add(eq)?
            .wrapping_add(lt.shift_left(StagedVal::u32(1))?)?
            .wrapping_add(ge.shift_left(StagedVal::u32(2))?)?;
        b.ret(out)
    })
    .unwrap();

    let m = mb.finish().unwrap();
    let it = Interp::new(&m).unwrap();
    let emitted = emit_rust_with(
        &m,
        &RustOptions {
            crate_attrs: false,
            ..RustOptions::default()
        },
    )
    .expect("emit");

    let dir = scratch("hostile");
    let harness = format!(
        r#"#![allow(dead_code, unused_variables, unused_assignments, unreachable_code, unused_comparisons)]
mod m {{
{code}
}}
fn main() {{
    for &(a, b, c) in &[(1u32, 2u32, 12u32), (1, 2, 13), (1, 2, 14), (u32::MAX, 5, 0)] {{
        println!("{{}}", m::tricky(a, b, c));
    }}
}}
"#,
        code = emitted.code
    );
    let rs_path = dir.join("hostile.rs");
    let exe_path = dir.join("hostile");
    std::fs::write(&rs_path, harness).unwrap();
    let stdout = compile_and_run_bin(&rs_path, &exe_path, &["-C", "overflow-checks=on"]);
    let got: Vec<u32> = stdout.lines().map(|l| l.trim().parse().unwrap()).collect();

    let mut want = Vec::new();
    for (a, b, c) in [
        (1u32, 2u32, 12u32),
        (1, 2, 13),
        (1, 2, 14),
        (u32::MAX, 5, 0),
    ] {
        let v = it
            .call(
                "tricky",
                &mut [
                    Value::Int(Int::U32, i128::from(a)),
                    Value::Int(Int::U32, i128::from(b)),
                    Value::Int(Int::U32, i128::from(c)),
                ],
                None,
            )
            .unwrap()
            .bits()
            .unwrap() as u32;
        want.push(v);
    }
    assert_eq!(got, want);
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn emitted_rust_hygiene_wide_nested_arrays_ref_snapshots_live_shadowing_and_pruned_round_trip() {
    use std::collections::BTreeMap;
    use warpspec_lir::build::{StagedArg, TypedVal};
    use warpspec_lir::ir::Table;

    // 1. Wide-tuple comparison with user local literally named `ws_ca0`, plus nested array
    //    `[[T; 1]; 2]` over a 13-tuple `T` differing only in row 1, plus `Arg::Value` passed
    //    to `Pass::Ref` alongside `&mut` on the same local (`take(snapshot, bump(&mut x))`).
    let t13 = Ty::Tuple(vec![Ty::Int(Int::U32); 13]);
    let row_ty = Ty::Array(Box::new(t13.clone()), 1);
    let mat_ty = Ty::Array(Box::new(row_ty.clone()), 2);

    let mut mb = ModuleBuilder::new();
    mb.func("bump", Ty::Int(Int::U32), false, |fb| {
        let x = fb.param_typed::<u32>("x", Pass::RefMut)?;
        let mut b = fb.body();
        b.assign_typed(&x, x.get() + TypedVal::lit(10u32))?;
        b.ret(x.get())
    })
    .unwrap();
    mb.func("combine_ref", Ty::Int(Int::U32), false, |fb| {
        let a = fb.param_typed::<u32>("a", Pass::Ref)?;
        let b_in = fb.param_typed::<u32>("b", Pass::Value)?;
        fb.body().ret(a.get() * TypedVal::lit(100u32) + b_in.get())
    })
    .unwrap();
    mb.func("hygiene", Ty::Int(Int::U32), false, |fb| {
        let k = fb.param_typed::<u32>("k", Pass::Value)?;
        let mut b = fb.body();
        // RHS local literally named `ws_ca0` must not be captured by the wide-tuple temp!
        let lhs = b.let_val(
            "lhs",
            StagedVal::tuple((0..13u32).map(StagedVal::u32).collect()),
        )?;
        let ws_ca0 = b.let_val(
            "ws_ca0",
            StagedVal::tuple(
                (0..13u32)
                    .map(|i| {
                        if i == 12 {
                            k.get().into_val()
                        } else {
                            StagedVal::u32(i)
                        }
                    })
                    .collect(),
            ),
        )?;
        let eq_wide = lhs.get().binary(BinOp::Eq, ws_ca0.get())?.cast(Int::U32)?;

        // Nested array `[[T; 1]; 2]` differing ONLY at `[1][0]`.
        let r0 = StagedVal::array(t13.clone(), vec![lhs.get()])?;
        let r1_a = StagedVal::array(t13.clone(), vec![lhs.get()])?;
        let r1_b = StagedVal::array(t13, vec![ws_ca0.get()])?;
        let m_a = b.let_val(
            "m_a",
            StagedVal::array(row_ty.clone(), vec![r0.clone(), r1_a])?,
        )?;
        let m_b = b.let_val("m_b", StagedVal::array(row_ty, vec![r0, r1_b])?)?;
        assert_eq!(m_a.ty(), &mat_ty);
        let eq_mat = m_a.get().binary(BinOp::Eq, m_b.get())?.cast(Int::U32)?;
        let lt_mat = m_a.get().binary(BinOp::Lt, m_b.get())?.cast(Int::U32)?;

        // `Arg::Value(x)` passed to `Pass::Ref` while next arg mutably borrows `x`.
        let x = b.let_typed("x", k.get())?;
        let snap = TypedVal::<u32>::from_val(b.call(
            "combine_ref",
            vec![
                StagedArg::value(x.get()),
                StagedArg::value(b.call("bump", vec![StagedArg::place(x.place().into_staged())])?),
            ],
        )?)?;

        let out = eq_wide
            .wrapping_add(eq_mat.shift_left(StagedVal::u32(1))?)?
            .wrapping_add(lt_mat.shift_left(StagedVal::u32(2))?)?
            .wrapping_add(snap.into_val().shift_left(StagedVal::u32(4))?)?;
        b.ret(out)
    })
    .unwrap();

    // 2. Top-level helper named `state` alongside `live_state` (emitted as `live::state`):
    //    `live_step` calls top-level `state`, which must resolve to `super::state`, NOT `live::state`!
    //    Also add a constant named `ws_empty` + empty array literal to verify hygienic empty-array binding,
    //    and entry points so the emitted source can round-trip back through `warpspec_lir::lower`.
    let state_ty = Ty::Array(Box::new(Ty::Int(Int::U64)), 1);
    let bits_ty = Ty::Array(Box::new(Ty::Int(Int::U64)), 1);
    mb.set_init(1, vec![0], 1).set_check_deadlock(false);
    mb.add_u64_const("W", 1).unwrap();
    mb.add_bool_const("CHECK_DEADLOCK", false).unwrap();
    mb.add_u32_const("ws_empty", 7).unwrap();
    mb.func(
        "empty_with_const",
        Ty::Array(Box::new(Ty::Int(Int::U32)), 0),
        false,
        |fb| {
            let mut b = fb.body();
            let _ = b.let_val("c", b.const_val("ws_empty")?)?;
            b.ret(StagedVal::array(Ty::Int(Int::U32), vec![])?)
        },
    )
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
        let w = s.get().index(StagedVal::u64(0))?;
        fb.body().ret(w)
    })
    .unwrap();
    mb.func("state", Ty::Int(Int::U64), false, |fb| {
        let s = fb.param("s", state_ty.clone(), Pass::Ref)?;
        let w = s.get().index(StagedVal::u64(0))?;
        fb.body().ret(w.wrapping_add(StagedVal::u64(77))?)
    })
    .unwrap();
    let mut tables = BTreeMap::new();
    tables.insert(
        "atom_names".into(),
        Table::List(vec![Table::Str("a".into()), Table::Str("b".into())]),
    );
    tables.insert("fair".into(), Table::List(vec![]));
    tables.insert("init".into(), Table::List(vec![]));
    tables.insert("action".into(), Table::List(vec![]));
    tables.insert("checks".into(), Table::List(vec![]));
    tables.insert("solutions".into(), Table::List(vec![]));
    mb.build_live(1, 1, tables, |lb| {
        lb.func("live_state", Ty::Int(Int::U32), |fb| {
            let _s = fb.param("s", state_ty.clone(), Pass::Ref)?;
            let _init = fb.param_typed::<bool>("init", Pass::Value)?;
            let _out = fb.param("out", bits_ty.clone(), Pass::RefMut)?;
            fb.body().ret(TypedVal::lit(0u32))
        })?;
        lb.func("live_step", Ty::Int(Int::U32), |fb| {
            let s = fb.param("s", state_ty.clone(), Pass::Ref)?;
            let _t = fb.param("t", state_ty.clone(), Pass::Ref)?;
            let _real = fb.param_typed::<bool>("real", Pass::Value)?;
            let out = fb.param("out", bits_ty.clone(), Pass::RefMut)?;
            let mut b = fb.body();
            let v = b.call("state", vec![StagedArg::local_ref(&s)])?;
            b.assign(out.place().index(StagedVal::u64(0))?, v)?;
            b.ret(TypedVal::lit(0u32))
        })
    })
    .unwrap();

    let m = mb.finish().unwrap();
    let it = Interp::new(&m).unwrap();
    let emitted = emit_rust_with(
        &m,
        &RustOptions {
            crate_attrs: false,
            ..RustOptions::default()
        },
    )
    .expect("emit");

    let dir = scratch("hygiene");
    let harness = format!(
        r#"#![allow(dead_code, unused_variables, unused_assignments, unreachable_code, unused_comparisons)]
mod m {{
{code}
}}
fn main() {{
    for &k in &[5u32, 12u32, 20u32] {{
        println!("h {{}}", m::hygiene(k));
    }}
    let mut eb = [0u64; 1];
    assert_eq!(m::live::step(&[3], &[4], true, &mut eb), 0);
    println!("live {{}}", eb[0]);
}}
"#,
        code = emitted.code
    );
    let rs_path = dir.join("hygiene.rs");
    let exe_path = dir.join("hygiene");
    std::fs::write(&rs_path, harness).unwrap();
    let stdout = compile_and_run_bin(&rs_path, &exe_path, &["-C", "overflow-checks=on"]);
    let got: Vec<&str> = stdout.lines().map(str::trim).collect();

    let mut want = Vec::new();
    for k in [5u32, 12u32, 20u32] {
        let v = it
            .call("hygiene", &mut [Value::Int(Int::U32, k.into())], None)
            .unwrap()
            .bits()
            .unwrap() as u32;
        want.push(format!("h {v}"));
    }
    let mut eb_args = [
        Value::Array(vec![Value::Int(Int::U64, 3)]),
        Value::Array(vec![Value::Int(Int::U64, 4)]),
        Value::Bool(true),
        Value::Array(vec![Value::Int(Int::U64, 0)]),
    ];
    assert_eq!(
        it.call("live_step", &mut eb_args, None).unwrap().bits(),
        Some(0)
    );
    let Value::Array(eb_ws) = &eb_args[3] else {
        unreachable!()
    };
    want.push(format!("live {}", eb_ws[0].bits().unwrap()));
    assert_eq!(got, want);

    // Confirm a `super::state` shadowing model AND intra-`live` call (`live_step` calling
    // `live_state` when a same-signature top-level `state` exists) BOTH round-trip back through
    // `lower` with `Liveness::Lowered` intact and dispatch to the exact right target in `Interp`.
    let mut rt_mb = ModuleBuilder::new();
    rt_mb.set_init(1, vec![0], 1).set_check_deadlock(false);
    rt_mb.add_u64_const("W", 1).unwrap();
    rt_mb.add_bool_const("CHECK_DEADLOCK", false).unwrap();
    rt_mb
        .func("state", Ty::Int(Int::U32), false, |fb| {
            let _s = fb.param("s", state_ty.clone(), Pass::Ref)?;
            let _init = fb.param_typed::<bool>("init", Pass::Value)?;
            let out = fb.param("out", bits_ty.clone(), Pass::RefMut)?;
            let mut b = fb.body();
            b.assign(out.place().index(StagedVal::u64(0))?, StagedVal::u64(999))?;
            b.ret(TypedVal::lit(0u32))
        })
        .unwrap();
    rt_mb
        .func("successors", Ty::Int(Int::U32), true, |fb| {
            let _s = fb.param("s", state_ty.clone(), Pass::Ref)?;
            fb.body().ret(TypedVal::lit(0u32))
        })
        .unwrap();
    rt_mb
        .func("invariants_hold", Ty::Int(Int::U32), false, |fb| {
            let _s = fb.param("s", state_ty.clone(), Pass::Ref)?;
            fb.body().ret(TypedVal::lit(0u32))
        })
        .unwrap();
    rt_mb
        .func("fingerprint", Ty::Int(Int::U64), false, |fb| {
            let s = fb.param("s", state_ty.clone(), Pass::Ref)?;
            let w = s.get().index(StagedVal::u64(0))?;
            fb.body().ret(w)
        })
        .unwrap();
    let mut rt_tables = BTreeMap::new();
    rt_tables.insert(
        "atom_names".into(),
        Table::List(vec![Table::Str("a".into()), Table::Str("b".into())]),
    );
    rt_tables.insert("fair".into(), Table::List(vec![]));
    rt_tables.insert("init".into(), Table::List(vec![]));
    rt_tables.insert("action".into(), Table::List(vec![]));
    rt_tables.insert("checks".into(), Table::List(vec![]));
    rt_tables.insert("solutions".into(), Table::List(vec![]));
    rt_mb
        .build_live(1, 1, rt_tables, |lb| {
            lb.func("live_helper", Ty::Int(Int::U64), |fb| {
                let v = fb.param_typed::<u64>("v", Pass::Value)?;
                fb.body().ret(v.get() + TypedVal::lit(50u64))
            })?;
            lb.func("live_state", Ty::Int(Int::U32), |fb| {
                let s = fb.param("s", state_ty.clone(), Pass::Ref)?;
                let _init = fb.param_typed::<bool>("init", Pass::Value)?;
                let out = fb.param("out", bits_ty.clone(), Pass::RefMut)?;
                let mut b = fb.body();
                let w = s.get().index(StagedVal::u64(0))?;
                let res = b.call("live_helper", vec![StagedArg::value(w)])?;
                b.assign(out.place().index(StagedVal::u64(0))?, res)?;
                b.ret(TypedVal::lit(0u32))
            })?;
            lb.func("live_step", Ty::Int(Int::U32), |fb| {
                let s = fb.param("s", state_ty.clone(), Pass::Ref)?;
                let t = fb.param("t", state_ty.clone(), Pass::Ref)?;
                let real = fb.param_typed::<bool>("real", Pass::Value)?;
                let out = fb.param("out", bits_ty.clone(), Pass::RefMut)?;
                let mut b = fb.body();
                // If `real`: call `live_state` (unqualified `state`); else call top-level `state` (`super::state`).
                b.if_else(
                    real.get(),
                    |tb| {
                        tb.call_stmt(
                            "live_state",
                            vec![
                                StagedArg::local_ref(&s),
                                StagedArg::value(TypedVal::lit(false)),
                                StagedArg::local_ref(&out),
                            ],
                        )
                    },
                    |eb| {
                        eb.call_stmt(
                            "state",
                            vec![
                                StagedArg::local_ref(&t),
                                StagedArg::value(TypedVal::lit(false)),
                                StagedArg::local_ref(&out),
                            ],
                        )
                    },
                )?;
                b.ret(TypedVal::lit(0u32))
            })
        })
        .unwrap();
    let rt_src_mod = rt_mb.finish().unwrap();
    let standalone = emit_rust(&rt_src_mod).expect("standalone emit");
    let rt_live = lower(&standalone).expect("round-trip lower with live_state + super::state");
    assert!(
        matches!(rt_live.live, Liveness::Lowered(_)),
        "round-trip dropped liveness: {:?}",
        rt_live.live
    );
    let rt_it = Interp::new(&rt_live).expect("interp round-tripped live");
    // real = true -> calls `live_state`, producing 3 + 50 = 53
    let mut rt_eb_live = [
        Value::Array(vec![Value::Int(Int::U64, 3)]),
        Value::Array(vec![Value::Int(Int::U64, 4)]),
        Value::Bool(true),
        Value::Array(vec![Value::Int(Int::U64, 0)]),
    ];
    assert_eq!(
        rt_it
            .call("live_step", &mut rt_eb_live, None)
            .unwrap()
            .bits(),
        Some(0)
    );
    assert_eq!(rt_eb_live[3], Value::Array(vec![Value::Int(Int::U64, 53)]));
    // real = false -> calls top-level `super::state`, producing 999
    let mut rt_eb_top = [
        Value::Array(vec![Value::Int(Int::U64, 3)]),
        Value::Array(vec![Value::Int(Int::U64, 4)]),
        Value::Bool(false),
        Value::Array(vec![Value::Int(Int::U64, 0)]),
    ];
    assert_eq!(
        rt_it
            .call("live_step", &mut rt_eb_top, None)
            .unwrap()
            .bits(),
        Some(0)
    );
    assert_eq!(rt_eb_top[3], Value::Array(vec![Value::Int(Int::U64, 999)]));

    // Confirm `emit_rust` refuses `Meta` / `consts` deadlock mismatch, `INIT_GENERATED` mismatch,
    // `Module::intern` by default, and overlapping array-element mutable borrows (`f(&mut a[0], &mut a[1])`),
    // while allowing disjoint tuple field mutable borrows (`f(&mut t.0, &mut t.1)`).
    let mut bad_meta = rt_src_mod.clone();
    bad_meta.meta.check_deadlock = true;
    assert!(emit_rust(&bad_meta).is_err());
    let mut bad_ig = rt_src_mod.clone();
    bad_ig.consts.push(warpspec_lir::ir::Const {
        name: "INIT_GENERATED".into(),
        ty: Ty::Int(Int::U64),
        value: warpspec_lir::ir::ConstVal::Int(99),
    });
    assert!(emit_rust(&bad_ig).is_err());
    // Disabling `emit_meta_consts` must still validate explicit constants against `Meta`.
    assert!(
        emit_rust_with(
            &bad_ig,
            &RustOptions {
                emit_meta_consts: false,
                ..RustOptions::default()
            }
        )
        .is_err()
    );
    let mut with_intern = rt_src_mod.clone();
    with_intern.intern = Some(warpspec_lir::ir::Intern::default());
    assert!(emit_rust(&with_intern).is_err());
    assert!(
        emit_rust_with(
            &with_intern,
            &RustOptions {
                allow_omitted_intern: true,
                ..RustOptions::default()
            }
        )
        .is_ok()
    );

    // Overlapping array mutable borrows rejected cleanly; disjoint tuple borrows accepted & compile.
    let mut mb_borrow = ModuleBuilder::new();
    mb_borrow
        .func("swap2", Ty::Unit, false, |fb| {
            let a = fb.param_typed::<u32>("a", Pass::RefMut)?;
            let b = fb.param_typed::<u32>("b", Pass::RefMut)?;
            let mut body = fb.body();
            let tmp = body.let_typed("tmp", a.get())?;
            body.assign_typed(&a, b.get())?;
            body.assign_typed(&b, tmp.get())?;
            body.ret_unit()
        })
        .unwrap();
    assert!(
        mb_borrow
            .func("bad_arr_split", Ty::Unit, false, |fb| {
                let mut b = fb.body();
                let arr = b.let_val(
                    "arr",
                    StagedVal::array(
                        Ty::Int(Int::U32),
                        vec![StagedVal::u32(1), StagedVal::u32(2)],
                    )?,
                )?;
                b.call_stmt(
                    "swap2",
                    vec![
                        StagedArg::place(arr.place().index(StagedVal::u64(0))?),
                        StagedArg::place(arr.place().index(StagedVal::u64(1))?),
                    ],
                )?;
                b.ret_unit()
            })
            .is_err(),
        "builder must reject overlapping array mutable borrows"
    );
    // Also verify `emit_rust` independently refuses raw hand-constructed aliased call IR.
    let mut raw_borrow_mod = mb_borrow.finish().unwrap();
    raw_borrow_mod.funcs.push(warpspec_lir::ir::Func {
        name: "raw_bad_alias".into(),
        params: vec![],
        sink: false,
        ret: Ty::Unit,
        locals: vec![warpspec_lir::ir::LocalDecl {
            name: "x".into(),
            ty: Ty::Int(Int::U32),
        }],
        labels: 0,
        body: warpspec_lir::ir::Block {
            stmts: vec![
                warpspec_lir::ir::Stmt::Let {
                    local: warpspec_lir::ir::Local(0),
                    init: warpspec_lir::ir::Expr {
                        kind: warpspec_lir::ir::ExprKind::Int(0),
                        ty: Ty::Int(Int::U32),
                    },
                },
                warpspec_lir::ir::Stmt::Expr(warpspec_lir::ir::Expr {
                    kind: warpspec_lir::ir::ExprKind::Call {
                        func: "swap2".into(),
                        args: vec![
                            warpspec_lir::ir::Arg::Place(warpspec_lir::ir::Place::Local(
                                warpspec_lir::ir::Local(0),
                            )),
                            warpspec_lir::ir::Arg::Place(warpspec_lir::ir::Place::Local(
                                warpspec_lir::ir::Local(0),
                            )),
                        ],
                        sink: false,
                    },
                    ty: Ty::Unit,
                }),
            ],
        },
    });
    assert!(emit_rust(&raw_borrow_mod).is_err());

    let mut mb_tup_split = ModuleBuilder::new();
    mb_tup_split
        .func("swap2", Ty::Unit, false, |fb| {
            let a = fb.param_typed::<u32>("a", Pass::RefMut)?;
            let b = fb.param_typed::<u32>("b", Pass::RefMut)?;
            let mut body = fb.body();
            let tmp = body.let_typed("tmp", a.get())?;
            body.assign_typed(&a, b.get())?;
            body.assign_typed(&b, tmp.get())?;
            body.ret_unit()
        })
        .unwrap();
    mb_tup_split
        .func("ok_tup_split", Ty::Int(Int::U32), false, |fb| {
            let mut b = fb.body();
            let tup = b.let_val(
                "tup",
                StagedVal::tuple(vec![StagedVal::u32(1), StagedVal::u32(2)]),
            )?;
            b.call_stmt(
                "swap2",
                vec![
                    StagedArg::place(tup.place().field(0)?),
                    StagedArg::place(tup.place().field(1)?),
                ],
            )?;
            b.ret(tup.get().field(0)?)
        })
        .unwrap();
    let tup_code = emit_rust(&mb_tup_split.finish().unwrap()).expect("disjoint tuple borrows emit");
    let tup_rs = dir.join("tup_split.rs");
    let tup_rlib = dir.join("libtup_split.rlib");
    std::fs::write(&tup_rs, &tup_code).unwrap();
    compile_lib(&tup_rs, &tup_rlib, &["-C", "overflow-checks=on"])
        .expect("disjoint tuple compiles");

    // Dynamic-index array-of-tuples disjoint field borrows (`&mut a[i].0, &mut a[j].1`) are
    // valid Rust and must be accepted, whereas mutable-then-snapshot (`f(&mut x, &{ x })`)
    // causes E0503 in rustc and must be rejected cleanly.
    let mut mb_arr_tup = ModuleBuilder::new();
    mb_arr_tup
        .func("swap2", Ty::Unit, false, |fb| {
            let a = fb.param_typed::<u32>("a", Pass::RefMut)?;
            let b = fb.param_typed::<u32>("b", Pass::RefMut)?;
            let mut body = fb.body();
            let tmp = body.let_typed("tmp", a.get())?;
            body.assign_typed(&a, b.get())?;
            body.assign_typed(&b, tmp.get())?;
            body.ret_unit()
        })
        .unwrap();
    mb_arr_tup
        .func("ok_arr_tup_split", Ty::Int(Int::U32), false, |fb| {
            let i = fb.param_typed::<u64>("i", Pass::Value)?;
            let j = fb.param_typed::<u64>("j", Pass::Value)?;
            let mut b = fb.body();
            let pair_ty = Ty::Tuple(vec![Ty::Int(Int::U32), Ty::Int(Int::U32)]);
            let arr = b.let_val(
                "arr",
                StagedVal::fill(
                    StagedVal::tuple(vec![StagedVal::u32(1), StagedVal::u32(2)]),
                    2,
                ),
            )?;
            assert_eq!(arr.ty(), &Ty::Array(Box::new(pair_ty), 2));
            b.call_stmt(
                "swap2",
                vec![
                    StagedArg::place(arr.place().index(i.get().into_val())?.field(0)?),
                    StagedArg::place(arr.place().index(j.get().into_val())?.field(1)?),
                ],
            )?;
            b.ret(arr.get().index(StagedVal::u64(0))?.field(0)?)
        })
        .unwrap();
    let arr_tup_code =
        emit_rust(&mb_arr_tup.finish().unwrap()).expect("dynamic array-of-tuple disjoint fields");
    let arr_tup_rs = dir.join("arr_tup_split.rs");
    let arr_tup_rlib = dir.join("libarr_tup_split.rlib");
    std::fs::write(&arr_tup_rs, &arr_tup_code).unwrap();
    compile_lib(&arr_tup_rs, &arr_tup_rlib, &["-C", "overflow-checks=on"])
        .expect("dynamic array-of-tuple compiles");

    let mut mb_mut_then_snap = ModuleBuilder::new();
    mb_mut_then_snap
        .func("mut_then_ref", Ty::Int(Int::U32), false, |fb| {
            let dst = fb.param_typed::<u32>("dst", Pass::RefMut)?;
            let snap = fb.param_typed::<u32>("snap", Pass::Ref)?;
            fb.body().ret(dst.get() + snap.get())
        })
        .unwrap();
    assert!(
        mb_mut_then_snap
            .func("bad_mut_then_snap", Ty::Int(Int::U32), false, |fb| {
                let mut b = fb.body();
                let x = b.let_typed::<u32>("x", TypedVal::lit(5u32))?;
                let r = b.call(
                    "mut_then_ref",
                    vec![
                        StagedArg::place(x.place().into_staged()),
                        StagedArg::value(x.get()),
                    ],
                )?;
                b.ret(r)
            })
            .is_err()
    );

    // Shared borrow first, then mutable borrow inside a later place argument's index expression
    // (`f(&x, &mut a[bump(&mut x)])`) causes E0502 in rustc and must be rejected cleanly.
    let mut mb_idx_mut = ModuleBuilder::new();
    mb_idx_mut
        .func("bump_idx", Ty::Int(Int::U64), false, |fb| {
            let x = fb.param_typed::<u64>("x", Pass::RefMut)?;
            let mut b = fb.body();
            b.assign_typed(&x, x.get() + TypedVal::lit(1u64))?;
            b.ret(TypedVal::lit(0u64))
        })
        .unwrap();
    mb_idx_mut
        .func("take_ref_and_mut", Ty::Int(Int::U64), false, |fb| {
            let x = fb.param_typed::<u64>("x", Pass::Ref)?;
            let elem = fb.param_typed::<u64>("elem", Pass::RefMut)?;
            let mut b = fb.body();
            b.assign_typed(&elem, elem.get() + TypedVal::lit(1u64))?;
            b.ret(x.get())
        })
        .unwrap();
    assert!(
        mb_idx_mut
            .func("bad_idx_mut", Ty::Int(Int::U64), false, |fb| {
                let mut b = fb.body();
                let x = b.let_typed::<u64>("x", TypedVal::lit(0u64))?;
                let arr = b.let_val("arr", StagedVal::fill(StagedVal::u64(0), 2))?;
                let idx = b.call("bump_idx", vec![StagedArg::place(x.place().into_staged())])?;
                let r = b.call(
                    "take_ref_and_mut",
                    vec![
                        StagedArg::place(x.place().into_staged()),
                        StagedArg::place(arr.place().index(idx)?),
                    ],
                )?;
                b.ret(r)
            })
            .is_err()
    );

    // Alias-aware borrow check: `let r = &mut x; take(&x, &mut a[bump(&mut *r)])` must also be rejected.
    let mut mb_alias_mut = ModuleBuilder::new();
    mb_alias_mut
        .func("bump_idx", Ty::Int(Int::U64), false, |fb| {
            let x = fb.param_typed::<u64>("x", Pass::RefMut)?;
            let mut b = fb.body();
            b.assign_typed(&x, x.get() + TypedVal::lit(1u64))?;
            b.ret(TypedVal::lit(0u64))
        })
        .unwrap();
    mb_alias_mut
        .func("take_ref_and_mut", Ty::Int(Int::U64), false, |fb| {
            let x = fb.param_typed::<u64>("x", Pass::Ref)?;
            let elem = fb.param_typed::<u64>("elem", Pass::RefMut)?;
            let mut b = fb.body();
            b.assign_typed(&elem, elem.get() + TypedVal::lit(1u64))?;
            b.ret(x.get())
        })
        .unwrap();
    assert!(
        mb_alias_mut
            .func("bad_alias_idx_mut", Ty::Int(Int::U64), false, |fb| {
                let mut b = fb.body();
                let x = b.let_typed::<u64>("x", TypedVal::lit(0u64))?;
                let r = b.let_ref("r", x.place().into_staged(), true)?;
                let arr = b.let_val("arr", StagedVal::fill(StagedVal::u64(0), 2))?;
                let idx = b.call("bump_idx", vec![StagedArg::place(r.place())])?;
                let out = b.call(
                    "take_ref_and_mut",
                    vec![
                        StagedArg::place(x.place().into_staged()),
                        StagedArg::place(arr.place().index(idx)?),
                    ],
                )?;
                b.ret(out)
            })
            .is_err()
    );

    // Helper inside `mod live` reading `ON`, using `[u64; STATE_ATOMS]` in BOTH signature and body,
    // and using `(super::BIG_N as usize) >> 32` must resolve every const and type accurately,
    // while an unsupported local `mod live` const `FLAG` must block silent fallback to outer `FLAG`.
    let live_const_src = r#"
pub const W: usize = 1;
pub type State = [u64; W];
pub trait Sink { fn generated(&mut self); fn emit(&mut self, s: &State); fn overflow(&mut self); fn pruned(&mut self, c: u32); }
pub const INIT: [State; 1] = [[0]];
pub const INIT_GENERATED: u64 = 1;
pub const CHECK_DEADLOCK: bool = false;
pub const INVARIANT_NAMES: &[&str] = &[];
pub const INV_EVAL_ERROR: u32 = 1 << 30;
pub const INV_OVERFLOW: u32 = 1 << 29;
pub const ON: bool = false;
pub const STATE_ATOMS: usize = 2;
pub const BIG_N: u64 = 1u64 << 32;
pub const FLAG: bool = false;
pub fn successors<S: Sink>(_s: &State, _sink: &mut S) -> u32 { 0 }
pub fn invariants_hold(_s: &State) -> u32 { 0 }
pub fn fingerprint(s: &State) -> u64 { s[0] }
pub mod live {
    use super::*;
    pub const ON: bool = true;
    pub const STATE_ATOMS: usize = 1;
    pub const STEP_ATOMS: usize = 0;
    pub const ATOM_NAMES: &[&str] = &["a"];
    pub const FAIR: &[(bool, u32, u32)] = &[];
    pub const INIT: &[(&str, u32)] = &[];
    pub const ACTION: &[(&str, u32)] = &[];
    pub const CHECKS: &[(&str, &[(bool, &[u32], &[u32])], &[&[u32]])] = &[];
    pub const SOLUTIONS: &[(&[u32], &[u32], usize, &[&[u32]])] = &[];
    pub fn helper(arr: [u64; STATE_ATOMS]) -> u64 {
        let wide: [u64; (super::BIG_N as usize) >> 32] = [0u64; (super::BIG_N as usize) >> 32];
        if ON { (arr.len() + wide.len()) as u64 } else { 99 }
    }
    pub fn state(_s: &State, _init: bool, out: &mut [u64; 1]) -> u32 {
        out[0] = helper([0u64; STATE_ATOMS]);
        0
    }
    pub fn step(_s: &State, _t: &State, _real: bool, out: &mut [u64; 1]) -> u32 { let _ = out; 0 }
}
"#;
    let lc_mod = lower(live_const_src).expect("lower live ON/STATE_ATOMS/BIG_N");
    assert!(matches!(lc_mod.live, Liveness::Lowered(_)));
    let lc_it = Interp::new(&lc_mod).expect("interp live ON/STATE_ATOMS/BIG_N");
    let mut lc_args = [
        Value::Array(vec![Value::Int(Int::U64, 0)]),
        Value::Bool(false),
        Value::Array(vec![Value::Int(Int::U64, 0)]),
    ];
    assert_eq!(
        lc_it.call("live_state", &mut lc_args, None).unwrap().bits(),
        Some(0)
    );
    assert_eq!(
        lc_args[2],
        Value::Array(vec![Value::Int(Int::U64, 2)]),
        "live::helper must read live::ON (true), live::STATE_ATOMS (1) in sig & body, and (super::BIG_N as usize) >> 32 == 1"
    );

    // Local `const FLAG: bool = true` in `mod live` must block silent fallback to outer `FLAG = false`.
    let live_flag_src = live_const_src
        .replace(
            "pub const ON: bool = true;",
            "pub const ON: bool = true;\n    pub const FLAG: bool = true;",
        )
        .replace(
            "if ON { (arr.len() + wide.len()) as u64 } else { 99 }",
            "if FLAG { 1 } else { 0 }",
        );
    let lf_mod = lower(&live_flag_src).expect("outer lowers");
    assert!(
        matches!(lf_mod.live, Liveness::Unsupported(_)),
        "unsupported local const FLAG inside mod live must block fallback to outer FLAG"
    );

    for bad_helper in [
        "pub fn live_state(_s: &State, _init: bool, _out: &mut [u64; 1]) -> u32 { 0 }",
        "pub fn live_init(_s: &State, _out: &mut [u64; 1]) -> u32 { 0 }",
    ] {
        let live_dup_src = live_const_src.replace(
            "pub fn step(_s: &State, _t: &State, _real: bool, out: &mut [u64; 1]) -> u32 { let _ = out; 0 }",
            &format!(
                "pub fn step(_s: &State, _t: &State, _real: bool, out: &mut [u64; 1]) -> u32 {{ let _ = out; 0 }}\n    {bad_helper}"
            ),
        );
        let ld_mod = lower(&live_dup_src).expect("outer lowers");
        assert!(
            matches!(ld_mod.live, Liveness::Unsupported(_)),
            "reserved live hook name `{bad_helper}` must be rejected"
        );
    }

    // Parameter named `ON` in `live_state`, outer `const state: u64` shadowed by `live::state`,
    // top-level fn `ON()` shadowed by `live::ON`, `live::slot_of` alongside `emit_abi_helpers`,
    // and `camelCase` function name all emit warning-free Rust under `-D warnings`.
    let mut mb_live_param = ModuleBuilder::new();
    mb_live_param
        .set_init(1, vec![0], 1)
        .set_check_deadlock(false);
    mb_live_param.add_u64_const("state", 55).unwrap();
    mb_live_param
        .func("camelCaseFn", Ty::Int(Int::U64), false, |fb| {
            fb.body().ret(TypedVal::lit(1u64))
        })
        .unwrap();
    mb_live_param
        .func("ON", Ty::Int(Int::U64), false, |fb| {
            fb.body().ret(TypedVal::lit(2u64))
        })
        .unwrap();
    let mut lp_tables = BTreeMap::new();
    lp_tables.insert(
        "atom_names".into(),
        Table::List(vec![Table::Str("a".into())]),
    );
    lp_tables.insert("fair".into(), Table::List(vec![]));
    lp_tables.insert("init".into(), Table::List(vec![]));
    lp_tables.insert("action".into(), Table::List(vec![]));
    lp_tables.insert("checks".into(), Table::List(vec![]));
    lp_tables.insert("solutions".into(), Table::List(vec![]));
    mb_live_param
        .build_live(1, 0, lp_tables, |lb| {
            lb.func("slot_of", Ty::Int(Int::U64), |fb| {
                fb.body().ret(TypedVal::lit(9u64))
            })?;
            lb.func("live_state", Ty::Int(Int::U32), |fb| {
                let _s = fb.param("s", state_ty.clone(), Pass::Ref)?;
                let on_param = fb.param_typed::<bool>("ON", Pass::Value)?;
                let out = fb.param("out", bits_ty.clone(), Pass::RefMut)?;
                let mut b = fb.body();
                let c_state = b.const_val("state")?;
                let from_on = b.call("ON", vec![])?;
                let from_slot = b.call("slot_of", vec![])?;
                let combined = c_state.wrapping_add(from_on)?.wrapping_add(from_slot)?;
                b.assign(out.place().index(StagedVal::u64(0))?, combined)?;
                b.ret(on_param.get().cast::<u32>())
            })?;
            lb.func("live_step", Ty::Int(Int::U32), |fb| {
                let _s = fb.param("s", state_ty.clone(), Pass::Ref)?;
                let _t = fb.param("t", state_ty.clone(), Pass::Ref)?;
                let _real = fb.param_typed::<bool>("real", Pass::Value)?;
                let _out = fb.param("out", bits_ty.clone(), Pass::RefMut)?;
                fb.body().ret(TypedVal::lit(0u32))
            })
        })
        .unwrap();
    let lp_mod = mb_live_param.finish().unwrap();
    let lp_code = emit_rust_with(
        &lp_mod,
        &RustOptions {
            emit_abi_helpers: true,
            ..RustOptions::default()
        },
    )
    .expect("emit live param ON + const state + fn ON + live::slot_of + camelCaseFn")
    .code;
    let lp_rs = dir.join("live_param_on.rs");
    let lp_rlib = dir.join("liblive_param_on.rlib");
    std::fs::write(&lp_rs, &lp_code).unwrap();
    compile_lib(&lp_rs, &lp_rlib, &["-C", "overflow-checks=on"])
        .expect("live param ON, outer const state, super::ON(), live::slot_of, and camelCaseFn compile warning-free");

    // Raw liveness IR using bare hook name `step_fault` is rejected by `emit_rust`.
    let mut raw_bare_live = lp_mod.clone();
    if let Liveness::Lowered(live) = &mut raw_bare_live.live {
        let mut bare = live.funcs[0].clone();
        bare.name = "step_fault".into();
        live.funcs.push(bare);
    }
    assert!(emit_rust(&raw_bare_live).is_err());

    // Reserved ABI helper names (`slot_of`, `load`, `store`, `successors_inline`) are rejected by
    // both `ModuleBuilder::func` and `emit_rust` because `lir::rust::lower` skips them.
    let mut mb_slot = ModuleBuilder::new();
    mb_slot.set_init(1, vec![0], 1).set_check_deadlock(false);
    assert!(
        mb_slot
            .func("slot_of", Ty::Int(Int::U64), false, |fb| {
                fb.body().ret(TypedVal::lit(0u64))
            })
            .is_err()
    );
    let mut raw_slot_mod = mb_slot.finish().unwrap();
    raw_slot_mod.funcs.push(warpspec_lir::ir::Func {
        name: "slot_of".into(),
        params: vec![],
        sink: false,
        ret: Ty::Int(Int::U64),
        locals: vec![],
        labels: 0,
        body: warpspec_lir::ir::Block {
            stmts: vec![warpspec_lir::ir::Stmt::Return(Some(
                warpspec_lir::ir::Expr {
                    kind: warpspec_lir::ir::ExprKind::Int(0),
                    ty: Ty::Int(Int::U64),
                },
            ))],
        },
    });
    assert!(emit_rust(&raw_slot_mod).is_err());

    // Alias parent borrow conflict: `let r = &mut x; swap2(&mut x.0, &mut r.1)` must be rejected.
    let mut mb_parent_alias = ModuleBuilder::new();
    mb_parent_alias
        .func("swap2", Ty::Unit, false, |fb| {
            let a = fb.param_typed::<u32>("a", Pass::RefMut)?;
            let b = fb.param_typed::<u32>("b", Pass::RefMut)?;
            let mut body = fb.body();
            let tmp = body.let_typed("tmp", a.get())?;
            body.assign_typed(&a, b.get())?;
            body.assign_typed(&b, tmp.get())?;
            body.ret_unit()
        })
        .unwrap();
    assert!(
        mb_parent_alias
            .func("bad_parent_alias", Ty::Unit, false, |fb| {
                let mut b = fb.body();
                let x = b.let_val(
                    "x",
                    StagedVal::tuple(vec![StagedVal::u32(1), StagedVal::u32(2)]),
                )?;
                let r = b.let_ref("r", x.place(), true)?;
                b.call_stmt(
                    "swap2",
                    vec![
                        StagedArg::place(x.place().field(0)?),
                        StagedArg::place(r.place().field(1)?),
                    ],
                )?;
                b.ret_unit()
            })
            .is_err()
    );

    // Nested disjoint reborrow: `let r = &mut x; let a = &mut r.0; swap2(&mut *a, &mut r.1)`
    // IS valid Rust and must be accepted and compile cleanly.
    let mut mb_nested_reborrow = ModuleBuilder::new();
    mb_nested_reborrow
        .func("swap2", Ty::Unit, false, |fb| {
            let a = fb.param_typed::<u32>("a", Pass::RefMut)?;
            let b = fb.param_typed::<u32>("b", Pass::RefMut)?;
            let mut body = fb.body();
            let tmp = body.let_typed("tmp", a.get())?;
            body.assign_typed(&a, b.get())?;
            body.assign_typed(&b, tmp.get())?;
            body.ret_unit()
        })
        .unwrap();
    mb_nested_reborrow
        .func("ok_nested_reborrow", Ty::Int(Int::U32), false, |fb| {
            let mut b = fb.body();
            let x = b.let_val(
                "x",
                StagedVal::tuple(vec![StagedVal::u32(1), StagedVal::u32(2)]),
            )?;
            let r = b.let_ref("r", x.place(), true)?;
            let a = b.let_ref("a", r.place().field(0)?, true)?;
            b.call_stmt(
                "swap2",
                vec![
                    StagedArg::place(a.place()),
                    StagedArg::place(r.place().field(1)?),
                ],
            )?;
            b.ret(x.get().field(0)?)
        })
        .unwrap();
    let nr_code = emit_rust(&mb_nested_reborrow.finish().unwrap())
        .expect("nested disjoint reborrow emits cleanly");
    let nr_rs = dir.join("nested_reborrow.rs");
    let nr_rlib = dir.join("libnested_reborrow.rlib");
    std::fs::write(&nr_rs, &nr_code).unwrap();
    compile_lib(&nr_rs, &nr_rlib, &["-C", "overflow-checks=on"])
        .expect("nested disjoint reborrow compiles cleanly");

    // `live::ON = ENABLED` with local `const`/`static` `ENABLED = true` vs outer `ENABLED = false`,
    // or a conditional `#[cfg(any())] const ON: bool = false`, must NOT silently disable liveness.
    for local_decl in [
        "pub const ENABLED: bool = true;",
        "pub static ENABLED: bool = true;",
    ] {
        let on_shadow_src = live_const_src
            .replace(
                "pub const ON: bool = false;",
                "pub const ENABLED: bool = false;",
            )
            .replace(
                "pub const ON: bool = true;",
                &format!("{local_decl}\n    pub const ON: bool = ENABLED;"),
            );
        assert!(
            lower(&on_shadow_src).is_err(),
            "live::ON referencing `{local_decl}` must error instead of reading outer false"
        );
    }
    let cfg_on_src = live_const_src.replace(
        "pub const ON: bool = true;",
        "#[cfg(any())]\n    pub const ON: bool = false;\n    pub const ON: bool = true;",
    );
    assert!(
        lower(&cfg_on_src).is_err(),
        "conditional #[cfg(...)] inside mod live must be rejected instead of reading disabled ON"
    );
    let cfg_mod_src = live_const_src.replace(
        "pub mod live {",
        "#[cfg(any())]\npub mod live { pub const ON: bool = false; }\npub mod live {",
    );
    assert!(
        lower(&cfg_mod_src).is_err(),
        "conditional #[cfg(any())] on mod live must be rejected"
    );
    let nvptx_cfg_mod_src = live_const_src.replace(
        "pub mod live {",
        "#[cfg(not(target_arch = \"nvptx64\"))]\npub mod live {",
    );
    assert!(
        matches!(
            lower(&nvptx_cfg_mod_src)
                .expect("standard host-only cfg on mod live lowers")
                .live,
            Liveness::Lowered(_)
        ),
        "standard #[cfg(not(target_arch = \"nvptx64\"))] on mod live must remain accepted"
    );
    let cfg_attr_src = live_const_src.replace(
        "pub const ON: bool = true;",
        "#[cfg_attr(all(), allow(dead_code))]\n    pub const ON: bool = true;",
    );
    assert!(
        lower(&cfg_attr_src).is_err(),
        "#[cfg_attr(...)] inside mod live must be rejected"
    );

    // Mutable references and assignments to temporaries (`set42(&mut { y })`,
    // `*(&mut { y }) = 42`, `combine(&mut { y }, &mut y)`, `let _r = &mut { y }`,
    // and `{ [y] }[0] = 42`) must all be refused by `lir::rust::lower`.
    for bad_stmt in [
        "set42(&mut { y });",
        "*(&mut { y }) = 42;",
        "let _ = combine(&mut { y }, &mut y);",
        "let _r = &mut { y };",
        "{ [y] }[0] = 42;",
    ] {
        let mut_tmp_src = format!(
            r#"
pub const W: usize = 1;
pub type State = [u64; W];
pub trait Sink {{ fn generated(&mut self); fn emit(&mut self, s: &State); fn overflow(&mut self); fn pruned(&mut self, c: u32); }}
pub const INIT: [State; 1] = [[0]];
pub const INIT_GENERATED: u64 = 1;
pub const CHECK_DEADLOCK: bool = false;
pub const INVARIANT_NAMES: &[&str] = &[];
pub const INV_EVAL_ERROR: u32 = 1 << 30;
pub const INV_OVERFLOW: u32 = 1 << 29;
pub fn successors<S: Sink>(_s: &State, _sink: &mut S) -> u32 {{ 0 }}
pub fn invariants_hold(_s: &State) -> u32 {{ 0 }}
pub fn fingerprint(s: &State) -> u64 {{ s[0] }}
fn set42(p: &mut u32) {{ *p = 42; }}
fn combine(a: &u32, b: &mut u32) -> u32 {{ *b = 42; *a }}
pub fn bad_mut_tmp() -> u32 {{
    let mut y: u32 = 7;
    {bad_stmt}
    y
}}
"#
        );
        let mut_tmp_err = lower(&mut_tmp_src)
            .expect_err(&format!("{bad_stmt} must be rejected"))
            .reason;
        assert!(
            mut_tmp_err.contains("mutable reference to a temporary")
                || mut_tmp_err.contains("assignment to a temporary"),
            "{bad_stmt}: {mut_tmp_err}"
        );
    }

    // Output buffer parameter named `bits` (instead of `out`) in `live_state`/`live_step`
    // round-trips cleanly through `emit_rust -> lower`, and an earlier parameter named `out`
    // (`state(out: &State, init: bool, bits: &mut [u64; 1])`) is NOT rewritten to `&mut [u64; 1]`.
    let renamed_out_src = live_const_src.replace(
        "pub fn state(_s: &State, _init: bool, out: &mut [u64; 1]) -> u32 {\n        out[0] = helper([0u64; STATE_ATOMS]);\n        0\n    }",
        "pub fn state(out: &State, _init: bool, bits: &mut [u64; 1]) -> u32 {\n        let _ = out[0];\n        bits[0] = helper([0u64; STATE_ATOMS]);\n        0\n    }",
    );
    let ro_mod = lower(&renamed_out_src).expect("lower with input named `out` and buffer `bits`");
    assert!(matches!(ro_mod.live, Liveness::Lowered(_)));
    warpspec_lir::emit(&ro_mod, warpspec_lir::Dialect::Cuda)
        .expect("C backend accepts lowered live::state with first param named `out`");

    // Unconditional duplicate `mod live` is rejected independently of `#[cfg]`.
    let dup_live_mod_src =
        format!("{live_const_src}\npub mod live {{ pub const ON: bool = false; }}\n");
    assert!(
        lower(&dup_live_mod_src).is_err(),
        "unconditional duplicate mod live must be rejected"
    );

    // Conditional `#[cfg(...)]` on a `let` statement inside a live helper must NOT be lowered
    // as unconditional (liveness falls back to `Liveness::Unsupported`), and inside a top-level
    // safety function it fails `lower()` outright.
    let cfg_let_src = live_const_src.replace(
        "if ON { (arr.len() + wide.len()) as u64 } else { 99 }",
        "let bit = 0u64; #[cfg(any())] let bit = 1u64; bit + (arr.len() + wide.len()) as u64",
    );
    assert_ne!(cfg_let_src, live_const_src);
    assert!(
        matches!(
            lower(&cfg_let_src).expect("safety lowers").live,
            Liveness::Unsupported(ref why) if why.contains("conditional cfg attribute")
        ),
        "conditional #[cfg(...)] on statement inside live helper must produce Liveness::Unsupported"
    );
    let top_cfg_let_src = live_const_src.replace(
        "pub fn invariants_hold(_s: &State) -> u32 { 0 }",
        "pub fn invariants_hold(_s: &State) -> u32 { let r = 0u32; #[cfg(any())] let r = 1u32; r }",
    );
    assert!(
        lower(&top_cfg_let_src).is_err(),
        "conditional #[cfg(...)] on statement inside safety function must be rejected"
    );

    // Raw identifier `const r#FLAG: bool = true;` inside `mod live` must NOT fall back to an
    // outer `FLAG = false`.
    let raw_shadow_src = live_const_src
        .replace(
            "pub const ON: bool = true;",
            "pub const ON: bool = true;\n    pub const r#FLAG: bool = true;",
        )
        .replace(
            "if ON { (arr.len() + wide.len()) as u64 } else { 99 }",
            "(FLAG as u64) + (arr.len() + wide.len()) as u64",
        );
    assert_ne!(raw_shadow_src, live_const_src);
    assert!(
        matches!(
            lower(&raw_shadow_src).expect("safety lowers").live,
            Liveness::Unsupported(ref why) if why.contains("FLAG")
        ),
        "raw-identifier local const r#FLAG in mod live must not fall back to outer FLAG"
    );

    // Valid write through a mutable reference to a real place (`*(&mut y) = 42;`) must remain
    // accepted and mutate `y` identically to Rust.
    let valid_deref_src = r#"
pub const W: usize = 1;
pub type State = [u64; W];
pub trait Sink { fn generated(&mut self); fn emit(&mut self, s: &State); fn overflow(&mut self); fn pruned(&mut self, c: u32); }
pub const INIT: [State; 1] = [[0]];
pub const INIT_GENERATED: u64 = 1;
pub const CHECK_DEADLOCK: bool = false;
pub const INVARIANT_NAMES: &[&str] = &[];
pub const INV_EVAL_ERROR: u32 = 1 << 30;
pub const INV_OVERFLOW: u32 = 1 << 29;
pub fn successors<S: Sink>(_s: &State, _sink: &mut S) -> u32 { 0 }
pub fn invariants_hold(_s: &State) -> u32 { 0 }
pub fn fingerprint(s: &State) -> u64 { s[0] }
pub fn write_via_ref() -> u32 {
    let mut y: u32 = 7;
    *(&mut y) = 42;
    y
}
"#;
    let vd_mod = lower(valid_deref_src).expect("*(&mut y) = 42 must lower");
    let vd_it = Interp::new(&vd_mod).unwrap();
    assert_eq!(
        vd_it.call("write_via_ref", &mut [], None).unwrap(),
        Value::Int(Int::U32, 42)
    );

    // Signed-minimum switch arm (`i32::MIN`, `i64::MIN`) round-trips cleanly through
    // `ModuleBuilder -> emit_rust -> lower`.
    let mut mb_min = ModuleBuilder::new();
    mb_min.set_init(1, vec![0], 1).set_check_deadlock(false);
    mb_min.add_u64_const("W", 1).unwrap();
    mb_min.add_bool_const("CHECK_DEADLOCK", false).unwrap();
    mb_min
        .func("successors", Ty::Int(Int::U32), true, |fb| {
            let _s = fb.param("s", state_ty.clone(), Pass::Ref)?;
            fb.body().ret(TypedVal::lit(0u32))
        })
        .unwrap();
    mb_min
        .func("invariants_hold", Ty::Int(Int::U32), false, |fb| {
            let _s = fb.param("s", state_ty.clone(), Pass::Ref)?;
            fb.body().ret(TypedVal::lit(0u32))
        })
        .unwrap();
    mb_min
        .func("fingerprint", Ty::Int(Int::U64), false, |fb| {
            let s = fb.param("s", state_ty.clone(), Pass::Ref)?;
            let w = s.get().index(StagedVal::u64(0))?;
            fb.body().ret(w)
        })
        .unwrap();
    mb_min
        .func("switch_min", Ty::Int(Int::U32), false, |fb| {
            let x = fb.param_typed::<i32>("x", Pass::Value)?;
            fb.body().switch(x.get(), |sw| {
                sw.arm(&[i128::from(i32::MIN)], |b| b.ret(TypedVal::lit(1u32)))?;
                sw.default(|b| b.ret(TypedVal::lit(2u32)))
            })
        })
        .unwrap();
    let min_mod = mb_min.finish().unwrap();
    let min_emitted = emit_rust_with(&min_mod, &RustOptions::default()).unwrap();
    let min_rs = dir.join("switch_min.rs");
    let min_rlib = dir.join("libswitch_min.rlib");
    std::fs::write(&min_rs, &min_emitted.code).unwrap();
    compile_lib(&min_rs, &min_rlib, &["-C", "overflow-checks=on"])
        .expect("i32::MIN switch arm compiles cleanly");
    let min_rt = lower(&min_emitted.code).expect("i32::MIN switch arm round-trips through lower");
    let min_it = Interp::new(&min_rt).unwrap();
    assert_eq!(
        min_it
            .call(
                "switch_min",
                &mut [Value::Int(Int::I32, i128::from(i32::MIN))],
                None
            )
            .unwrap(),
        Value::Int(Int::U32, 1)
    );
    assert_eq!(
        min_it
            .call("switch_min", &mut [Value::Int(Int::I32, 0)], None)
            .unwrap(),
        Value::Int(Int::U32, 2)
    );

    // Raw local & function identifiers (`let x = 1; let r#x = 2; r#x`, `fn r#helper`) normalize
    // consistently at both definition and reference sites.
    let raw_local_src = r#"
pub const W: usize = 1;
pub type State = [u64; W];
pub trait Sink { fn generated(&mut self); fn emit(&mut self, s: &State); fn overflow(&mut self); fn pruned(&mut self, c: u32); }
pub const INIT: [State; 1] = [[0]];
pub const INIT_GENERATED: u64 = 1;
pub const CHECK_DEADLOCK: bool = false;
pub const INVARIANT_NAMES: &[&str] = &[];
pub const INV_EVAL_ERROR: u32 = 1 << 30;
pub const INV_OVERFLOW: u32 = 1 << 29;
pub fn successors<S: Sink>(_s: &State, _sink: &mut S) -> u32 { 0 }
fn r#helper() -> u32 { let x = 1u32; let r#x = 2u32; r#x }
pub fn invariants_hold(_s: &State) -> u32 { helper() }
pub fn fingerprint(s: &State) -> u64 { s[0] }
"#;
    let rl_mod = lower(raw_local_src).expect("lower raw local/fn identifiers");
    let rl_it = Interp::new(&rl_mod).unwrap();
    assert_eq!(
        rl_it
            .call(
                "invariants_hold",
                &mut [Value::Array(vec![Value::Int(Int::U64, 0)])],
                None
            )
            .unwrap(),
        Value::Int(Int::U32, 2)
    );

    // Raw attribute `#[r#cfg(any())]` on a statement and `#[cfg(any())]` inside `INIT` must
    // both be rejected.
    let raw_cfg_src = raw_local_src.replace(
        "let x = 1u32; let r#x = 2u32; r#x",
        "let x = 0u32; #[r#cfg(any())] let x = 1u32; x",
    );
    assert!(
        lower(&raw_cfg_src).is_err(),
        "#[r#cfg(any())] on let statement must be rejected"
    );
    let init_cfg_src = raw_local_src.replace(
        "pub const INIT: [State; 1] = [[0]];",
        "pub const INIT: [State; 1] = [#[cfg(any())] [1], [0]];",
    );
    assert!(
        lower(&init_cfg_src).is_err(),
        "#[cfg(any())] inside INIT array must be rejected"
    );

    // Shadowing a primitive integer type (`mod i32`, `union i32`, `extern crate self as i32`,
    // `use aliases::i32::{self};`, `use aliases::*;`, or top-level `macro_rules!`) must be
    // rejected so `i32::MIN` can never disagree with Rust.
    for shadow_prefix in [
        "mod i32 { pub const MIN: core::primitive::i32 = 0; }\n",
        "union i32 { a: u8 }\n",
        "extern crate self as i32;\npub const MIN: core::primitive::i32 = 0;\n",
        "mod aliases { pub mod i32 { pub const MIN: core::primitive::i32 = 0; } }\nuse aliases::i32::{self};\n",
        "mod aliases { pub mod i32 { pub const MIN: core::primitive::i32 = 0; } }\nuse aliases::*;\n",
        "macro_rules! mk { () => { mod i32 { pub const MIN: core::primitive::i32 = 0; } }; }\nmk!();\n",
    ] {
        let shadow_src = format!(
            "{shadow_prefix}{}",
            raw_local_src.replace(
                "pub fn invariants_hold(_s: &State) -> u32 { helper() }",
                "pub fn invariants_hold(_s: &State) -> u32 { match 0i32 { i32::MIN => 1, _ => 0 } }",
            )
        );
        assert!(
            lower(&shadow_src).is_err(),
            "primitive shadowing `{shadow_prefix}` must be rejected"
        );
    }

    // Top-level `#[cfg_attr(all(), cfg(any()))]` on a function must be rejected instead of
    // silently lowering a function that rustc removes.
    let cfg_attr_fn_src = raw_local_src.replace(
        "fn r#helper() -> u32",
        "#[cfg_attr(all(), cfg(any()))]\nfn r#helper() -> u32",
    );
    assert!(
        lower(&cfg_attr_fn_src).is_err(),
        "top-level #[cfg_attr(..., cfg(...))] on function must be rejected"
    );

    // Raw trace decoder name `r#pruned_var` still gets the `&[u64]` cursor slice lowering.
    let raw_pruned_src =
        model_src("trace_pruned").replace("pub fn pruned_var", "pub fn r#pruned_var");
    assert_ne!(raw_pruned_src, model_src("trace_pruned"));
    let rp_mod = lower_checking_pruned(&raw_pruned_src).expect("r#pruned_var lowers");
    assert!(
        rp_mod.pruned_trace.as_ref().is_some_and(Result::is_ok),
        "r#pruned_var trace decoder must lower cleanly"
    );

    // `meta.symmetry = true` without `canon`, and `meta.runtime = false` with `rt_start`, must
    // both be refused by `emit_rust` instead of flipping metadata on re-lowering.
    let mut sym_no_canon = min_mod.clone();
    sym_no_canon.meta.symmetry = true;
    assert!(
        emit_rust(&sym_no_canon).is_err(),
        "emit_rust must refuse meta.symmetry=true when no canon function is defined"
    );
    let mut rt_mismatch = min_mod.clone();
    rt_mismatch.funcs.push(warpspec_lir::ir::Func {
        name: "rt_start".into(),
        params: vec![],
        sink: false,
        ret: Ty::Int(Int::U64),
        locals: vec![],
        labels: 0,
        body: warpspec_lir::ir::Block {
            stmts: vec![warpspec_lir::ir::Stmt::Return(Some(
                warpspec_lir::ir::Expr {
                    kind: warpspec_lir::ir::ExprKind::Int(0),
                    ty: Ty::Int(Int::U64),
                },
            ))],
        },
    });
    assert!(
        emit_rust(&rt_mismatch).is_err(),
        "emit_rust must refuse rt_start when meta.runtime=false"
    );

    // Aggregate comparison where RHS mutates LHS via an expression block (`x == ('l0: { x = [2]; ... })`)
    // snapshots LHS by value first so rustc accepts it without E0506 and agrees with `Interp` (`false`).
    let mut mb_agg_cmp = ModuleBuilder::new();
    mb_agg_cmp.set_init(1, vec![0], 1).set_check_deadlock(false);
    mb_agg_cmp.add_u64_const("W", 1).unwrap();
    mb_agg_cmp.add_bool_const("CHECK_DEADLOCK", false).unwrap();
    mb_agg_cmp
        .func("successors", Ty::Int(Int::U32), true, |fb| {
            let _s = fb.param("s", state_ty.clone(), Pass::Ref)?;
            fb.body().ret(TypedVal::lit(0u32))
        })
        .unwrap();
    mb_agg_cmp
        .func("invariants_hold", Ty::Int(Int::U32), false, |fb| {
            let _s = fb.param("s", state_ty.clone(), Pass::Ref)?;
            fb.body().ret(TypedVal::lit(0u32))
        })
        .unwrap();
    mb_agg_cmp
        .func("fingerprint", Ty::Int(Int::U64), false, |fb| {
            let s = fb.param("s", state_ty.clone(), Pass::Ref)?;
            let w = s.get().index(StagedVal::u64(0))?;
            fb.body().ret(w)
        })
        .unwrap();
    mb_agg_cmp
        .func("cmp_mut_rhs", Ty::Bool, false, |fb| {
            let mut b = fb.body();
            let arr_ty = Ty::Array(Box::new(Ty::Int(Int::U32)), 1);
            let x = b.let_val(
                "x",
                StagedVal::array(Ty::Int(Int::U32), vec![StagedVal::u32(1)])?,
            )?;
            let rhs = b.expr_block(arr_ty, |bb, lbl| {
                bb.assign(
                    x.place(),
                    StagedVal::array(Ty::Int(Int::U32), vec![StagedVal::u32(2)])?,
                )?;
                bb.exit_val(
                    lbl,
                    StagedVal::array(Ty::Int(Int::U32), vec![StagedVal::u32(2)])?,
                )
            })?;
            let eq = x.get().eq(rhs)?;
            b.ret(eq)
        })
        .unwrap();
    let agg_mod = mb_agg_cmp.finish().unwrap();
    let agg_it = Interp::new(&agg_mod).unwrap();
    assert_eq!(
        agg_it.call("cmp_mut_rhs", &mut [], None).unwrap(),
        Value::Bool(false)
    );
    let agg_emitted = emit_rust_with(&agg_mod, &RustOptions::default()).unwrap();
    let agg_rs = dir.join("agg_cmp_mut.rs");
    let agg_rlib = dir.join("libagg_cmp_mut.rlib");
    std::fs::write(&agg_rs, &agg_emitted.code).unwrap();
    compile_lib(&agg_rs, &agg_rlib, &["-C", "overflow-checks=on"])
        .expect("aggregate comparison with mutating RHS compiles cleanly without E0506");
    let agg_rt = lower(&agg_emitted.code).expect("aggregate comparison round-trips through lower");
    let agg_rt_it = Interp::new(&agg_rt).unwrap();
    assert_eq!(
        agg_rt_it.call("cmp_mut_rhs", &mut [], None).unwrap(),
        Value::Bool(false)
    );

    // `super::` paths outside `mod live` (e.g. top-level `super::helper()` or `super::W`) must
    // be rejected instead of misresolving to the model's own items.
    let super_fn_src = raw_local_src.replace(
        "pub fn invariants_hold(_s: &State) -> u32 { helper() }",
        "pub fn invariants_hold(_s: &State) -> u32 { super::helper() }",
    );
    assert!(
        lower(&super_fn_src).is_err(),
        "super::helper() in top-level safety function must be rejected"
    );
    let super_const_src = raw_local_src.replace(
        "pub fn invariants_hold(_s: &State) -> u32 { helper() }",
        "pub fn invariants_hold(_s: &State) -> u32 { super::W as u32 }",
    );
    assert!(
        lower(&super_const_src).is_err(),
        "super::W in top-level safety function must be rejected"
    );

    // Inline `sink.pruned(1u32)` without `INIT_PRUNED` or `pruned_<k>` preserves
    // `meta.pruned_checks = true` across `emit_rust -> lower_checking_pruned`.
    let mut mb_inline_pruned = ModuleBuilder::new();
    mb_inline_pruned
        .set_init(1, vec![0], 1)
        .set_check_deadlock(false);
    mb_inline_pruned.meta_mut().pruned_checks = true;
    mb_inline_pruned.meta_mut().pruned_lowered = true;
    mb_inline_pruned.add_u64_const("W", 1).unwrap();
    mb_inline_pruned
        .add_bool_const("CHECK_DEADLOCK", false)
        .unwrap();
    mb_inline_pruned
        .func("successors", Ty::Int(Int::U32), true, |fb| {
            let _s = fb.param("s", state_ty.clone(), Pass::Ref)?;
            let mut b = fb.body();
            b.sink_pruned(TypedVal::lit(1u32))?;
            b.ret(TypedVal::lit(0u32))
        })
        .unwrap();
    mb_inline_pruned
        .func("invariants_hold", Ty::Int(Int::U32), false, |fb| {
            let _s = fb.param("s", state_ty.clone(), Pass::Ref)?;
            fb.body().ret(TypedVal::lit(0u32))
        })
        .unwrap();
    mb_inline_pruned
        .func("fingerprint", Ty::Int(Int::U64), false, |fb| {
            let s = fb.param("s", state_ty.clone(), Pass::Ref)?;
            let w = s.get().index(StagedVal::u64(0))?;
            fb.body().ret(w)
        })
        .unwrap();
    mb_inline_pruned
        .func("enabled", Ty::Int(Int::U64), false, |fb| {
            let _s = fb.param("s", state_ty.clone(), Pass::Ref)?;
            fb.body().ret(TypedVal::lit(0u64))
        })
        .unwrap();
    mb_inline_pruned
        .func("build", Ty::Int(Int::U32), true, |fb| {
            let _s = fb.param("s", state_ty.clone(), Pass::Ref)?;
            let _slot = fb.param_typed::<u32>("slot", Pass::Value)?;
            fb.body().ret(TypedVal::lit(0u32))
        })
        .unwrap();
    let ip_mod = mb_inline_pruned.finish().unwrap();
    let ip_emitted = emit_rust_with(&ip_mod, &RustOptions::default()).unwrap();
    let ip_rt = lower_checking_pruned(&ip_emitted.code).expect("inline sink.pruned round-trips");
    assert!(
        ip_rt.meta.pruned_checks,
        "inline sink.pruned(...) must preserve meta.pruned_checks = true on re-lowering"
    );
    // Also passes through `lower_model` (which runs `lower()` first, sees `HAS_PRUNED_CHECKS`,
    // and retries with `lower_checking_pruned()`).
    let ip_lowered = warpspec_lir::lower_model(
        &ip_emitted.code,
        "inline_pruned",
        warpspec_lir::Dialect::Cuda,
    )
    .expect("inline sink.pruned passes lower_model");
    assert!(ip_lowered.module.meta.pruned_checks && ip_lowered.module.meta.pruned_lowered);

    // Unlowered `live::tableau` (when VIEW is off) must shadow top-level `fn tableau` instead of
    // silently calling the outer function.
    let tableau_shadow_src = live_const_src
        .replace(
            "pub fn invariants_hold(_s: &State) -> u32 { 0 }",
            "pub fn invariants_hold(_s: &State) -> u32 { 0 }\npub fn tableau() -> u64 { 0 }",
        )
        .replace(
            "pub fn helper(arr: [u64; STATE_ATOMS]) -> u64 {",
            "pub fn tableau() -> u64 { 1 }\n    pub fn helper(arr: [u64; STATE_ATOMS]) -> u64 {",
        )
        .replace(
            "if ON { (arr.len() + wide.len()) as u64 } else { 99 }",
            "tableau() + (arr.len() + wide.len()) as u64",
        );
    assert!(
        matches!(
            lower(&tableau_shadow_src).expect("safety lowers").live,
            Liveness::Unsupported(ref why) if why.contains("tableau")
        ),
        "unlowered live::tableau must not silently fall back to top-level fn tableau"
    );

    // `mod trace` calling a top-level helper named `init_pruned_var` via `super::init_pruned_var()`
    // round-trips cleanly through `emit_rust -> lower_checking_pruned`.
    let mut mb_trace_super = ModuleBuilder::new();
    mb_trace_super
        .set_init(1, vec![0], 1)
        .set_check_deadlock(false);
    mb_trace_super.meta_mut().pruned_checks = true;
    mb_trace_super.meta_mut().pruned_lowered = true;
    mb_trace_super.meta_mut().init_pruned = vec![1];
    mb_trace_super.add_u64_const("W", 1).unwrap();
    mb_trace_super
        .add_bool_const("CHECK_DEADLOCK", false)
        .unwrap();
    mb_trace_super
        .func("init_pruned_var", Ty::Int(Int::I64), false, |fb| {
            fb.body().ret(TypedVal::lit(42i64))
        })
        .unwrap();
    mb_trace_super
        .func("successors", Ty::Int(Int::U32), true, |fb| {
            let _s = fb.param("s", state_ty.clone(), Pass::Ref)?;
            fb.body().ret(TypedVal::lit(0u32))
        })
        .unwrap();
    mb_trace_super
        .func("invariants_hold", Ty::Int(Int::U32), false, |fb| {
            let _s = fb.param("s", state_ty.clone(), Pass::Ref)?;
            fb.body().ret(TypedVal::lit(0u32))
        })
        .unwrap();
    mb_trace_super
        .func("fingerprint", Ty::Int(Int::U64), false, |fb| {
            let s = fb.param("s", state_ty.clone(), Pass::Ref)?;
            let w = s.get().index(StagedVal::u64(0))?;
            fb.body().ret(w)
        })
        .unwrap();
    let mut ts_mod = mb_trace_super.finish().unwrap();
    ts_mod.pruned_trace = Some(Ok(warpspec_lir::ir::PrunedTrace {
        funcs: vec![warpspec_lir::ir::Func {
            name: "pruned_var".into(),
            params: vec![
                warpspec_lir::ir::Param {
                    local: warpspec_lir::ir::Local(0),
                    pass: Pass::Ref,
                },
                warpspec_lir::ir::Param {
                    local: warpspec_lir::ir::Local(1),
                    pass: Pass::Value,
                },
                warpspec_lir::ir::Param {
                    local: warpspec_lir::ir::Local(2),
                    pass: Pass::Ref,
                },
                warpspec_lir::ir::Param {
                    local: warpspec_lir::ir::Local(3),
                    pass: Pass::Value,
                },
            ],
            sink: false,
            ret: Ty::Unit,
            locals: vec![
                warpspec_lir::ir::LocalDecl {
                    name: "s".into(),
                    ty: state_ty.clone(),
                },
                warpspec_lir::ir::LocalDecl {
                    name: "slot".into(),
                    ty: Ty::Int(Int::U32),
                },
                warpspec_lir::ir::LocalDecl {
                    name: "cur".into(),
                    ty: Ty::Array(Box::new(Ty::Int(Int::U64)), 1),
                },
                warpspec_lir::ir::LocalDecl {
                    name: "var".into(),
                    ty: Ty::Int(Int::U32),
                },
            ],
            labels: 0,
            body: warpspec_lir::ir::Block {
                stmts: vec![warpspec_lir::ir::Stmt::Expr(warpspec_lir::ir::Expr {
                    kind: warpspec_lir::ir::ExprKind::Host(
                        warpspec_lir::ir::HostFn::VisitInt,
                        vec![warpspec_lir::ir::Expr {
                            kind: warpspec_lir::ir::ExprKind::Call {
                                func: "init_pruned_var".into(),
                                args: vec![],
                                sink: false,
                            },
                            ty: Ty::Int(Int::I64),
                        }],
                    ),
                    ty: Ty::Unit,
                })],
            },
        }],
        strings: vec![],
        init: vec![],
    }));
    let ts_emitted = emit_rust_with(&ts_mod, &RustOptions::default()).unwrap();
    assert!(
        ts_emitted.code.contains("super::init_pruned_var()"),
        "expected super::init_pruned_var() inside mod trace"
    );
    let ts_rt = lower_checking_pruned(&ts_emitted.code)
        .expect("mod trace super::init_pruned_var() round-trips");
    assert!(
        ts_rt.pruned_trace.as_ref().is_some_and(Result::is_ok),
        "mod trace super::init_pruned_var() must lower cleanly: {:?}",
        ts_rt.pruned_trace
    );

    // Raw module with inline `sink.pruned(...)` and `pruned_checks = false` must be refused by
    // `emit_rust` instead of silently stripping the check on re-lowering.
    let mut raw_unmarked_pruned = ip_mod.clone();
    raw_unmarked_pruned.meta.pruned_checks = false;
    raw_unmarked_pruned.meta.pruned_lowered = false;
    assert!(
        emit_rust(&raw_unmarked_pruned).is_err(),
        "emit_rust must refuse inline sink.pruned(...) without pruned_checks && pruned_lowered"
    );

    // `mod trace` calling `super::u0()` when `trace::u0()` exists (and no top-level `u0`) must
    // NOT bind to `trace::u0()`.
    let trace_super_u0_src = ts_emitted
        .code
        .replace(
            "pub fn pruned_var",
            "fn u0() -> i64 { 1 }\n    pub fn pruned_var",
        )
        .replace("super::init_pruned_var()", "super::u0()");
    let tsu_rt = lower_checking_pruned(&trace_super_u0_src).expect("safety lowers");
    assert!(
        tsu_rt.pruned_trace.as_ref().is_some_and(Result::is_err),
        "mod trace super::u0() must not bind to trace-local u0"
    );

    // `live::state` with an incompatible output-buffer array width (`&mut [u64; 2]` for 1 word)
    // must be rejected (`Liveness::Unsupported`) instead of silently rewritten to `&mut [u64; 1]`.
    let bad_out_width_src = live_const_src.replace(
        "pub fn state(_s: &State, _init: bool, out: &mut [u64; 1]) -> u32 {\n        out[0] = helper([0u64; STATE_ATOMS]);\n        0\n    }",
        "pub fn state(_s: &State, _init: bool, bits: &mut [u64; 2]) -> u32 {\n        bits[0] = helper([0u64; STATE_ATOMS]);\n        bits.len() as u32\n    }",
    );
    assert!(
        matches!(
            lower(&bad_out_width_src).expect("safety lowers").live,
            Liveness::Unsupported(ref why) if why.contains("expected 1 words")
        ),
        "live::state with &mut [u64; 2] when STATE_ATOMS=1 must not silently rewrite to [u64; 1]"
    );

    // A `mod live` helper named `invariant_failed` (or other safety/model hook names) must be
    // rejected (`Liveness::Unsupported`) so Cranelift/JIT never mistakes it for a safety hook.
    let live_inv_failed_src = live_const_src.replace(
        "pub fn helper(arr: [u64; STATE_ATOMS]) -> u64 {",
        "pub fn invariant_failed(_s: &State, _k: u32) -> u32 { 0 }\n    pub fn helper(arr: [u64; STATE_ATOMS]) -> u64 {",
    );
    assert!(
        matches!(
            lower(&live_inv_failed_src).expect("safety lowers").live,
            Liveness::Unsupported(ref why) if why.contains("invariant_failed")
        ),
        "live::invariant_failed must be rejected as a reserved model hook name"
    );

    // Referencing `HAS_PRUNED_CHECKS` as an ordinary bool constant round-trips cleanly through
    // `ModuleBuilder -> emit_rust -> lower`.
    let mut mb_hpc_ref = ModuleBuilder::new();
    mb_hpc_ref.set_init(1, vec![0], 1).set_check_deadlock(false);
    mb_hpc_ref.add_u64_const("W", 1).unwrap();
    mb_hpc_ref.add_bool_const("CHECK_DEADLOCK", false).unwrap();
    mb_hpc_ref
        .add_bool_const("HAS_PRUNED_CHECKS", false)
        .unwrap();
    mb_hpc_ref
        .func("successors", Ty::Int(Int::U32), true, |fb| {
            let _s = fb.param("s", state_ty.clone(), Pass::Ref)?;
            fb.body().ret(TypedVal::lit(0u32))
        })
        .unwrap();
    mb_hpc_ref
        .func("invariants_hold", Ty::Int(Int::U32), false, |fb| {
            let _s = fb.param("s", state_ty.clone(), Pass::Ref)?;
            let mut b = fb.body();
            let hpc = b.const_typed::<bool>("HAS_PRUNED_CHECKS")?;
            let as_u32 = hpc.cast::<u32>();
            b.ret(as_u32)
        })
        .unwrap();
    mb_hpc_ref
        .func("fingerprint", Ty::Int(Int::U64), false, |fb| {
            let s = fb.param("s", state_ty.clone(), Pass::Ref)?;
            let w = s.get().index(StagedVal::u64(0))?;
            fb.body().ret(w)
        })
        .unwrap();
    let hpc_mod = mb_hpc_ref.finish().unwrap();
    let hpc_emitted = emit_rust_with(&hpc_mod, &RustOptions::default()).unwrap();
    let hpc_rt = lower(&hpc_emitted.code).expect("HAS_PRUNED_CHECKS reference round-trips");
    let hpc_it = Interp::new(&hpc_rt).unwrap();
    assert_eq!(
        hpc_it
            .call(
                "invariants_hold",
                &mut [Value::Array(vec![Value::Int(Int::U64, 0)])],
                None
            )
            .unwrap(),
        Value::Int(Int::U32, 0)
    );

    // Top-level constant named `init_pruned_var` referenced inside `mod trace` is emitted as
    // `super::init_pruned_var` so it does not collide with `trace::init_pruned_var`, compiles
    // cleanly under `-D warnings`, and round-trips through `lower_checking_pruned`.
    let mut mb_trace_const = ModuleBuilder::new();
    mb_trace_const
        .set_init(1, vec![0], 1)
        .set_check_deadlock(false);
    mb_trace_const.meta_mut().pruned_checks = true;
    mb_trace_const.meta_mut().pruned_lowered = true;
    mb_trace_const.meta_mut().init_pruned = vec![1];
    mb_trace_const.add_u64_const("W", 1).unwrap();
    mb_trace_const
        .add_bool_const("CHECK_DEADLOCK", false)
        .unwrap();
    mb_trace_const
        .add_const(
            "init_pruned_var",
            Ty::Int(Int::I64),
            warpspec_lir::ir::ConstVal::Int(42),
        )
        .unwrap();
    mb_trace_const
        .func("successors", Ty::Int(Int::U32), true, |fb| {
            let _s = fb.param("s", state_ty.clone(), Pass::Ref)?;
            fb.body().ret(TypedVal::lit(0u32))
        })
        .unwrap();
    mb_trace_const
        .func("invariants_hold", Ty::Int(Int::U32), false, |fb| {
            let _s = fb.param("s", state_ty.clone(), Pass::Ref)?;
            fb.body().ret(TypedVal::lit(0u32))
        })
        .unwrap();
    mb_trace_const
        .func("fingerprint", Ty::Int(Int::U64), false, |fb| {
            let s = fb.param("s", state_ty.clone(), Pass::Ref)?;
            let w = s.get().index(StagedVal::u64(0))?;
            fb.body().ret(w)
        })
        .unwrap();
    let mut tc_mod = mb_trace_const.finish().unwrap();
    tc_mod.pruned_trace = Some(Ok(warpspec_lir::ir::PrunedTrace {
        funcs: vec![warpspec_lir::ir::Func {
            name: "pruned_var".into(),
            params: vec![
                warpspec_lir::ir::Param {
                    local: warpspec_lir::ir::Local(0),
                    pass: Pass::Ref,
                },
                warpspec_lir::ir::Param {
                    local: warpspec_lir::ir::Local(1),
                    pass: Pass::Value,
                },
                warpspec_lir::ir::Param {
                    local: warpspec_lir::ir::Local(2),
                    pass: Pass::Ref,
                },
                warpspec_lir::ir::Param {
                    local: warpspec_lir::ir::Local(3),
                    pass: Pass::Value,
                },
            ],
            sink: false,
            ret: Ty::Unit,
            locals: vec![
                warpspec_lir::ir::LocalDecl {
                    name: "s".into(),
                    ty: state_ty.clone(),
                },
                warpspec_lir::ir::LocalDecl {
                    name: "slot".into(),
                    ty: Ty::Int(Int::U32),
                },
                warpspec_lir::ir::LocalDecl {
                    name: "cur".into(),
                    ty: Ty::Array(Box::new(Ty::Int(Int::U64)), 1),
                },
                warpspec_lir::ir::LocalDecl {
                    name: "var".into(),
                    ty: Ty::Int(Int::U32),
                },
            ],
            labels: 0,
            body: warpspec_lir::ir::Block {
                stmts: vec![warpspec_lir::ir::Stmt::Expr(warpspec_lir::ir::Expr {
                    kind: warpspec_lir::ir::ExprKind::Host(
                        warpspec_lir::ir::HostFn::VisitInt,
                        vec![warpspec_lir::ir::Expr {
                            kind: warpspec_lir::ir::ExprKind::Const("init_pruned_var".into()),
                            ty: Ty::Int(Int::I64),
                        }],
                    ),
                    ty: Ty::Unit,
                })],
            },
        }],
        strings: vec![],
        init: vec![],
    }));
    let tc_emitted = emit_rust_with(&tc_mod, &RustOptions::default()).unwrap();
    assert!(
        tc_emitted.code.contains("super::init_pruned_var"),
        "expected super::init_pruned_var inside mod trace"
    );
    let tc_rs = dir.join("trace_const_super.rs");
    let tc_rlib = dir.join("libtrace_const_super.rlib");
    std::fs::write(&tc_rs, &tc_emitted.code).unwrap();
    compile_lib(&tc_rs, &tc_rlib, &["-C", "overflow-checks=on"])
        .expect("mod trace super::init_pruned_var const compiles cleanly");
    let tc_rt = lower_checking_pruned(&tc_emitted.code)
        .expect("mod trace super::init_pruned_var const round-trips");
    assert!(
        tc_rt.pruned_trace.as_ref().is_some_and(Result::is_ok),
        "mod trace super::init_pruned_var const must lower cleanly: {:?}",
        tc_rt.pruned_trace
    );

    // 1) Builder local named `m_FAIL` must NOT shadow global constant `FAIL` (`m_FAIL` in C/CUDA/MSL).
    // 2) Labeled unit switch in `invariants_hold` followed by `return` must round-trip cleanly.
    // 3) `sink_pruned(bump(&mut x))` evaluates `bump(&mut x)` BEFORE `if S::PRUNED`, so
    //    `PRUNED = false` preserves side effects identically to `Interp`.
    let mut mb_three = ModuleBuilder::new();
    mb_three.set_init(1, vec![0], 1).set_check_deadlock(false);
    mb_three.meta_mut().pruned_checks = true;
    mb_three.meta_mut().pruned_lowered = true;
    mb_three.add_u64_const("W", 1).unwrap();
    mb_three.add_bool_const("CHECK_DEADLOCK", false).unwrap();
    mb_three.add_u32_const("FAIL", 1).unwrap();
    mb_three
        .func("bump", Ty::Int(Int::U32), false, |fb| {
            let p = fb.param_typed::<u32>("p", Pass::RefMut)?;
            let mut b = fb.body();
            b.assign_typed(&p, TypedVal::lit(1u32))?;
            b.ret(TypedVal::lit(1u32))
        })
        .unwrap();
    mb_three
        .func("successors", Ty::Int(Int::U32), true, |fb| {
            let _s = fb.param("s", state_ty.clone(), Pass::Ref)?;
            let mut b = fb.body();
            let x = b.let_typed("x", TypedVal::lit(0u32))?;
            let code = b.call("bump", vec![StagedArg::place(x.place().into_staged())])?;
            b.sink_pruned(code)?;
            b.ret(x.get())
        })
        .unwrap();
    mb_three
        .func("invariants_hold", Ty::Int(Int::U32), false, |fb| {
            let s = fb.param("s", state_ty.clone(), Pass::Ref)?;
            let mut b = fb.body();
            let m_fail = b.let_typed("m_FAIL", TypedVal::lit(0u32))?;
            let out = b.let_typed("out", TypedVal::lit(0u32))?;
            let w0 = s.get().index(StagedVal::u64(0))?;
            b.labeled(|bb, lbl| {
                bb.switch(w0, |sw| {
                    sw.arm(&[0], |ab| {
                        let fail_c = ab.const_typed::<u32>("FAIL")?;
                        ab.assign_typed(&out, m_fail.get() | fail_c)?;
                        ab.exit_unit(lbl)
                    })?;
                    sw.default(|ab| ab.exit_unit(lbl))
                })
            })?;
            b.ret(out.get())
        })
        .unwrap();
    mb_three
        .func("fingerprint", Ty::Int(Int::U64), false, |fb| {
            let s = fb.param("s", state_ty.clone(), Pass::Ref)?;
            let w = s.get().index(StagedVal::u64(0))?;
            fb.body().ret(w)
        })
        .unwrap();
    let three_mod = mb_three.finish().unwrap();
    // Verify CUDA C++ output does not shadow `m_FAIL` with local `m_FAIL`.
    let three_cuda = warpspec_lir::emit(&three_mod, warpspec_lir::Dialect::Cuda)
        .expect("emit CUDA for m_FAIL local test");
    assert!(
        three_cuda.contains("v_m_FAIL"),
        "local `m_FAIL` must be disambiguated away from C global `m_FAIL`"
    );
    // Verify Rust output compiles cleanly, round-trips through `lower_checking_pruned`, AND
    // evaluates `bump(&mut x)` even when `Sink::PRUNED = false`.
    let three_emitted = emit_rust_with(&three_mod, &RustOptions::default()).unwrap();
    let three_rt =
        lower_checking_pruned(&three_emitted.code).expect("unit switch + sink_pruned round-trips");
    let three_it = Interp::new(&three_rt).unwrap();
    assert_eq!(
        three_it
            .call(
                "invariants_hold",
                &mut [Value::Array(vec![Value::Int(Int::U64, 0)])],
                None
            )
            .unwrap(),
        Value::Int(Int::U32, 1)
    );
    let three_harness = format!(
        r#"#![allow(dead_code, unused_variables, unused_assignments, unreachable_code, unused_comparisons)]
mod m {{
{code}
}}
struct NoPrune;
impl m::Sink for NoPrune {{
    const PRUNED: bool = false;
    fn generated(&mut self) {{}}
    fn emit(&mut self, _s: &m::State) {{}}
    fn overflow(&mut self) {{}}
    fn pruned(&mut self, _code: u32) {{ panic!("PRUNED=false must not call pruned"); }}
}}
fn main() {{
    let mut s = NoPrune;
    let r = m::successors(&[0u64], &mut s);
    let inv = m::invariants_hold(&[0u64]);
    println!("{{r}} {{inv}}");
}}
"#,
        code = three_emitted.code
    );
    let three_rs = dir.join("three_check.rs");
    let three_exe = dir.join("three_check");
    std::fs::write(&three_rs, &three_harness).unwrap();
    let three_out = compile_and_run_bin(&three_rs, &three_exe, &["-C", "overflow-checks=on"]);
    assert_eq!(
        three_out.trim(),
        "1 1",
        "PRUNED=false must still run bump(&mut x) -> 1 and invariants_hold -> 1"
    );

    // 1) `break` across a statement `match` into an enclosing loop must be rejected by `lower`.
    let break_match_src = r#"
pub const W: usize = 1;
pub type State = [u64; W];
pub trait Sink { fn generated(&mut self); fn emit(&mut self, s: &State); fn overflow(&mut self); fn pruned(&mut self, c: u32); }
pub const INIT: [State; 1] = [[0]];
pub const INIT_GENERATED: u64 = 1;
pub const CHECK_DEADLOCK: bool = false;
pub const INVARIANT_NAMES: &[&str] = &[];
pub const INV_EVAL_ERROR: u32 = 1 << 30;
pub const INV_OVERFLOW: u32 = 1 << 29;
pub fn successors<S: Sink>(_s: &State, _sink: &mut S) -> u32 { 0 }
pub fn invariants_hold(_s: &State) -> u32 {
    let mut n = 0u32;
    while n < 2 {
        n = n.wrapping_add(1);
        match 0u32 {
            0 => break,
            _ => {}
        }
    }
    n
}
pub fn fingerprint(s: &State) -> u64 { s[0] }
"#;
    assert!(
        lower(break_match_src).is_err(),
        "break across a statement match into an enclosing loop must be rejected"
    );
    let ret_match_src = break_match_src.replace(
        "let mut n = 0u32;\n    while n < 2 {\n        n = n.wrapping_add(1);\n        match 0u32 {\n            0 => break,\n            _ => {}\n        }\n    }\n    n",
        "match _s[0] { 0 => return 7u32, _ => {} }\n    9u32",
    );
    assert!(
        lower(&ret_match_src).is_err(),
        "return inside a statement match must be rejected"
    );
    let cont_match_src = break_match_src.replace("0 => break,", "0 => continue,");
    assert!(
        lower(&cont_match_src).is_err(),
        "continue across a statement match into an enclosing loop must be rejected"
    );
    let lbl_break_match_src = break_match_src.replace(
        "let mut n = 0u32;\n    while n < 2 {\n        n = n.wrapping_add(1);\n        match 0u32 {\n            0 => break,\n            _ => {}\n        }\n    }\n    n",
        "'done: { match _s[0] { 0 => break 'done, _ => {} } }\n    9u32",
    );
    assert!(
        lower(&lbl_break_match_src).is_err(),
        "labeled break across a statement match into an enclosing block must be rejected"
    );

    // 2) `sink_pruned(1u32 / divisor)` evaluates the division unconditionally before `if S::PRUNED`
    //    so `PRUNED = false` still faults on `divisor == 0` just like `Interp`.
    // 3) C++ keyword parameter name `static_cast` is sanitized to `v_static_cast` in CUDA C++.
    let mut mb_div_pruned = ModuleBuilder::new();
    mb_div_pruned
        .set_init(1, vec![0], 1)
        .set_check_deadlock(false);
    mb_div_pruned.meta_mut().pruned_checks = true;
    mb_div_pruned.meta_mut().pruned_lowered = true;
    mb_div_pruned.add_u64_const("W", 1).unwrap();
    mb_div_pruned
        .add_bool_const("CHECK_DEADLOCK", false)
        .unwrap();
    mb_div_pruned
        .func("id_kw", Ty::Int(Int::U32), false, |fb| {
            let p = fb.param_typed::<u32>("static_cast", Pass::Value)?;
            fb.body().ret(p.get())
        })
        .unwrap();
    mb_div_pruned
        .func("successors", Ty::Int(Int::U32), true, |fb| {
            let s = fb.param("s", state_ty.clone(), Pass::Ref)?;
            let mut b = fb.body();
            let d = TypedVal::<u32>::from_val(s.get().index(StagedVal::u64(0))?.cast(Int::U32)?)?;
            let q = TypedVal::lit(1u32) / d;
            b.sink_pruned(q)?;
            b.ret(TypedVal::lit(0u32))
        })
        .unwrap();
    mb_div_pruned
        .func("invariants_hold", Ty::Int(Int::U32), false, |fb| {
            let _s = fb.param("s", state_ty.clone(), Pass::Ref)?;
            fb.body().ret(TypedVal::lit(0u32))
        })
        .unwrap();
    mb_div_pruned
        .func("fingerprint", Ty::Int(Int::U64), false, |fb| {
            let s = fb.param("s", state_ty.clone(), Pass::Ref)?;
            let w = s.get().index(StagedVal::u64(0))?;
            fb.body().ret(w)
        })
        .unwrap();
    let dp_mod = mb_div_pruned.finish().unwrap();
    let dp_cuda = warpspec_lir::emit(&dp_mod, warpspec_lir::Dialect::Cuda)
        .expect("emit CUDA for static_cast");
    assert!(
        dp_cuda.contains("v_static_cast"),
        "C++ keyword `static_cast` must be sanitized in emitted CUDA"
    );
    let dp_emitted = emit_rust_with(&dp_mod, &RustOptions::default()).unwrap();
    let dp_harness = format!(
        r#"#![allow(dead_code, unused_variables, unused_assignments, unreachable_code, unused_comparisons)]
mod m {{
{code}
}}
struct NoPrune;
impl m::Sink for NoPrune {{
    const PRUNED: bool = false;
    fn generated(&mut self) {{}}
    fn emit(&mut self, _s: &m::State) {{}}
    fn overflow(&mut self) {{}}
    fn pruned(&mut self, _code: u32) {{}}
}}
fn main() {{
    let panicked = std::panic::catch_unwind(|| {{
        let mut s = NoPrune;
        m::successors(&[0u64], &mut s)
    }}).is_err();
    println!("{{panicked}}");
}}
"#,
        code = dp_emitted.code
    );
    let dp_rs = dir.join("div_pruned.rs");
    let dp_exe = dir.join("div_pruned");
    std::fs::write(&dp_rs, &dp_harness).unwrap();
    let dp_out = compile_and_run_bin(&dp_rs, &dp_exe, &["-C", "overflow-checks=on"]);
    assert_eq!(
        dp_out.trim(),
        "true",
        "division by zero in sink_pruned must still fault when PRUNED = false"
    );

    // 4) Nested sink call inside `sink_emit(make_state())` compiles cleanly without E0499, and
    //    omitting explicit `add_bool_const("CHECK_DEADLOCK", ...)` still emits valid CUDA C++.
    let mut mb_nested_sink = ModuleBuilder::new();
    mb_nested_sink
        .set_init(1, vec![0], 1)
        .set_check_deadlock(false);
    mb_nested_sink.add_u64_const("W", 1).unwrap();
    mb_nested_sink
        .func("make_state", state_ty.clone(), true, |fb| {
            let mut b = fb.body();
            b.sink_generated()?;
            b.ret(StagedVal::array(
                Ty::Int(Int::U64),
                vec![StagedVal::u64(7)],
            )?)
        })
        .unwrap();
    mb_nested_sink
        .func("successors", Ty::Int(Int::U32), true, |fb| {
            let _s = fb.param("s", state_ty.clone(), Pass::Ref)?;
            let mut b = fb.body();
            let next = b.call("make_state", vec![])?;
            b.sink_emit(next)?;
            b.ret(TypedVal::lit(1u32))
        })
        .unwrap();
    mb_nested_sink
        .func("invariants_hold", Ty::Int(Int::U32), false, |fb| {
            let _s = fb.param("s", state_ty.clone(), Pass::Ref)?;
            fb.body().ret(TypedVal::lit(0u32))
        })
        .unwrap();
    mb_nested_sink
        .func("fingerprint", Ty::Int(Int::U64), false, |fb| {
            let s = fb.param("s", state_ty.clone(), Pass::Ref)?;
            let w = s.get().index(StagedVal::u64(0))?;
            fb.body().ret(w)
        })
        .unwrap();
    mb_nested_sink
        .func("unit_ret_switch", Ty::Unit, false, |fb| {
            fb.body()
                .switch(StagedVal::u32(0), |sw| sw.default(|arm| arm.ret_unit()))
        })
        .unwrap();
    let ns_mod = mb_nested_sink.clone().finish().unwrap();
    let ns_cuda = warpspec_lir::emit(&ns_mod, warpspec_lir::Dialect::Cuda)
        .expect("emit CUDA without explicit CHECK_DEADLOCK const");
    assert!(
        !ns_cuda.contains("m_CHECK_DEADLOCK") && ns_cuda.contains("bool CHECK_DEADLOCK = false;"),
        "CUDA must emit CHECK_DEADLOCK from meta without referencing undeclared m_CHECK_DEADLOCK"
    );
    mb_nested_sink
        .func("discarded_unit_block", Ty::Unit, false, |fb| {
            let mut b = fb.body();
            let u = b.expr_block(Ty::Unit, |bb, lbl| bb.exit_val(lbl, StagedVal::unit()))?;
            b.expr_stmt(u)?;
            let x = b.let_val("x", StagedVal::unit())?;
            b.expr_stmt(x.get())?;
            b.ret_unit()
        })
        .unwrap();
    mb_nested_sink
        .func("bound_unit_block", Ty::Unit, false, |fb| {
            let mut b = fb.body();
            let u = b.expr_block(Ty::Unit, |bb, lbl| {
                let c = bb.call("unit_ret_switch", vec![])?;
                bb.exit_val(lbl, c)
            })?;
            let _bound = b.let_val("u", u)?;
            let u2 = b.expr_block(Ty::Unit, |bb, lbl| {
                bb.switch(StagedVal::u32(0), |sw| {
                    sw.default(|arm| arm.exit_val(lbl, StagedVal::unit()))
                })
            })?;
            let _bound2 = b.let_val("u2", u2)?;
            b.ret_unit()
        })
        .unwrap();
    mb_nested_sink
        .func("continue_switch", Ty::Int(Int::U32), false, |fb| {
            let mut b = fb.body();
            let n = b.let_typed("n", TypedVal::lit(0u32))?;
            let w_val = b.const_typed::<u64>("W")?;
            let _w_check = b.let_typed("w_check", (!w_val) + TypedVal::lit(1u64))?;
            b.while_loop(n.get().lt(TypedVal::lit(2u32)), |lb| {
                lb.assign_typed(&n, n.get() + TypedVal::lit(1u32))?;
                lb.switch(StagedVal::u32(1), |sw| {
                    sw.arm(&[0], |arm| arm.infinite_loop(|_| Ok(())))?;
                    sw.default(|arm| arm.continue_loop())
                })?;
                // Skipped by `continue` — would yield 202 if `continue` fell through.
                lb.assign_typed(&n, n.get() + TypedVal::lit(100u32))
            })?;
            b.ret(n.get())
        })
        .unwrap();
    let ns_mod = mb_nested_sink.finish().unwrap();
    let ns_emitted = emit_rust_with(&ns_mod, &RustOptions::default()).unwrap();
    let ns_rs = dir.join("nested_sink.rs");
    let ns_rlib = dir.join("libnested_sink.rlib");
    // Verify `const WORDS: usize = model::W;` matches the kernel ABI (`W: usize`).
    let ns_with_abi = format!("{}\npub const CHECK_WORDS: usize = W;\n", ns_emitted.code);
    std::fs::write(&ns_rs, &ns_with_abi).unwrap();
    compile_lib(&ns_rs, &ns_rlib, &["-C", "overflow-checks=on"]).expect(
        "nested sink_emit, unit ret switch, continue switch, unit blocks, and W: usize compile",
    );
    let ns_rt = lower(&ns_emitted.code)
        .expect("unit returning switch, continue switch, and unit blocks round-trip");
    assert!(ns_rt.func("unit_ret_switch").is_some());
    let ns_it = Interp::new(&ns_rt).unwrap();
    assert_eq!(
        ns_it.call("continue_switch", &mut [], None).unwrap(),
        Value::Int(Int::U32, 2)
    );

    // `let _: () = match 0u32 { _ => loop { break; } }; 1u32` and nested unit matches
    // (both unbraced `_ => noop()` and braced `_ => { noop() }`) lower cleanly and return `1`.
    let loop_break_match_src = raw_local_src.replace(
        "pub fn invariants_hold(_s: &State) -> u32 { helper() }",
        "fn noop() {}\nfn mark(code: &mut u32) { *code = 7; }\npub fn invariants_hold(_s: &State) -> u32 { let mut code = 0u32; let mut u = (); let () = u; u = mark(&mut code); let () = u; let _: () = match 0u32 { _ => loop { break; } }; let _: () = match 0u32 { _ => match 0u32 { _ => noop() } }; let _: () = match 0u32 { _ => match 0u32 { _ => { noop() } } }; let _: () = match 0u32 { _ => { if code == 7 { code = 8; } } }; let _: () = match 0u32 { _ => { while code < 9 { code = 9; } } }; code }",
    );
    let lbm_mod = lower(&loop_break_match_src)
        .expect("loop { break; }, nested unit match, and unit assign lower");
    let lbm_it = Interp::new(&lbm_mod).unwrap();
    assert_eq!(
        lbm_it
            .call(
                "invariants_hold",
                &mut [Value::Array(vec![Value::Int(Int::U64, 0)])],
                None
            )
            .unwrap(),
        Value::Int(Int::U32, 9)
    );
    // Conditional `#[cfg(any())]` on a unit tail block inside a match arm must be rejected.
    let cfg_tail_src = raw_local_src.replace(
        "pub fn invariants_hold(_s: &State) -> u32 { helper() }",
        "pub fn invariants_hold(_s: &State) -> u32 { let mut code = 0u32; let _: () = match 0u32 { _ => { #[cfg(any())] { code = 7; } } }; code }",
    );
    assert!(
        lower(&cfg_tail_src).is_err(),
        "#[cfg(any())] on unit tail block must be rejected"
    );

    // Raw module with consistent `W == meta.words == 1` but mismatched `SinkCall::Emit` operand
    // (`[u64; 2]`) — including inside `pruned_trace` — is refused by `emit_rust`.
    let mut bad_emit_raw = ns_mod.clone();
    bad_emit_raw.funcs.push(warpspec_lir::ir::Func {
        name: "bad_emit_fn".into(),
        params: vec![],
        sink: true,
        ret: Ty::Unit,
        locals: vec![],
        labels: 0,
        body: warpspec_lir::ir::Block {
            stmts: vec![warpspec_lir::ir::Stmt::Expr(warpspec_lir::ir::Expr {
                kind: warpspec_lir::ir::ExprKind::Sink(warpspec_lir::ir::SinkCall::Emit(Box::new(
                    warpspec_lir::ir::Expr {
                        kind: warpspec_lir::ir::ExprKind::Array(vec![
                            warpspec_lir::ir::Expr {
                                kind: warpspec_lir::ir::ExprKind::Int(0),
                                ty: Ty::Int(Int::U64),
                            },
                            warpspec_lir::ir::Expr {
                                kind: warpspec_lir::ir::ExprKind::Int(0),
                                ty: Ty::Int(Int::U64),
                            },
                        ]),
                        ty: Ty::Array(Box::new(Ty::Int(Int::U64)), 2),
                    },
                ))),
                ty: Ty::Unit,
            })],
        },
    });
    let err_msg = emit_rust(&bad_emit_raw)
        .expect_err("emit_rust must refuse sink.emit([u64; 2]) when W == 1")
        .reason;
    assert!(
        err_msg.contains("sink.emit expects [u64; 1]"),
        "expected sink.emit width error, got: {err_msg}"
    );
    // Also exercise `pruned_trace` sink-width validation specifically.
    let mut bad_trace_emit = ns_mod.clone();
    let mut bad_trace_fn = bad_emit_raw.funcs.pop().unwrap();
    bad_trace_fn.name = "pruned_var".into();
    bad_trace_emit.pruned_trace = Some(Ok(warpspec_lir::ir::PrunedTrace {
        funcs: vec![bad_trace_fn],
        strings: vec![],
        init: vec![],
    }));
    let trace_err_msg = emit_rust(&bad_trace_emit)
        .expect_err("emit_rust must refuse sink.emit([u64; 2]) inside pruned_trace when W == 1")
        .reason;
    assert!(
        trace_err_msg.contains("sink.emit expects [u64; 1]"),
        "expected trace sink.emit width error, got: {trace_err_msg}"
    );

    // Sink width inference finds `SinkCall::Emit` inside an assignment target's index expression
    // even when `meta.words == 0`.
    let mut mb_assign_idx_sink = ModuleBuilder::new();
    mb_assign_idx_sink
        .func("emit_in_idx", Ty::Unit, true, |fb| {
            let mut b = fb.body();
            let a = b.let_val(
                "a",
                StagedVal::array(Ty::Int(Int::U32), vec![StagedVal::u32(0)])?,
            )?;
            let idx = b.expr_block(Ty::Int(Int::U64), |bb, lbl| {
                bb.sink_emit(StagedVal::array(
                    Ty::Int(Int::U64),
                    vec![StagedVal::u64(7)],
                )?)?;
                bb.exit_val(lbl, StagedVal::u64(0))
            })?;
            b.assign(a.place().index(idx)?, StagedVal::u32(1))?;
            b.ret_unit()
        })
        .unwrap();
    let ais_emitted = emit_rust(&mb_assign_idx_sink.finish().unwrap())
        .expect("sink width inferred from assignment index expression");
    assert!(ais_emitted.contains("pub type State = [u64; 1];"));

    // Top-level constants named `ws_sink`, `ws_v`, `p`, and `j` must not collide with
    // generated sink, trace visitor, ABI helper, or `init_pruned_var` parameter bindings.
    let mut mb_ws_const = ModuleBuilder::new();
    mb_ws_const
        .set_init(1, vec![0], 1)
        .set_check_deadlock(false);
    mb_ws_const.meta_mut().pruned_checks = true;
    mb_ws_const.meta_mut().pruned_lowered = true;
    mb_ws_const.meta_mut().init_pruned = vec![1];
    mb_ws_const.add_u64_const("W", 1).unwrap();
    mb_ws_const.add_u32_const("ws_sink", 0).unwrap();
    mb_ws_const.add_u32_const("ws_v", 0).unwrap();
    mb_ws_const.add_u64_const("p", 0).unwrap();
    mb_ws_const.add_u64_const("j", 0).unwrap();
    mb_ws_const
        .func("successors", Ty::Int(Int::U32), true, |fb| {
            let _s = fb.param("s", state_ty.clone(), Pass::Ref)?;
            let mut b = fb.body();
            b.sink_generated()?;
            let c = b.const_typed::<u32>("ws_sink")?;
            b.ret(c)
        })
        .unwrap();
    mb_ws_const
        .func("invariants_hold", Ty::Int(Int::U32), false, |fb| {
            let _s = fb.param("s", state_ty.clone(), Pass::Ref)?;
            fb.body().ret(TypedVal::lit(0u32))
        })
        .unwrap();
    mb_ws_const
        .func("fingerprint", Ty::Int(Int::U64), false, |fb| {
            let s = fb.param("s", state_ty.clone(), Pass::Ref)?;
            let w = s.get().index(StagedVal::u64(0))?;
            fb.body().ret(w)
        })
        .unwrap();
    let mut ws_c_mod = mb_ws_const.finish().unwrap();
    ws_c_mod.pruned_trace = ts_mod.pruned_trace.clone();
    if let Some(Ok(pt)) = &mut ws_c_mod.pruned_trace {
        pt.funcs[0].body.stmts = vec![warpspec_lir::ir::Stmt::Expr(warpspec_lir::ir::Expr {
            kind: warpspec_lir::ir::ExprKind::Host(
                warpspec_lir::ir::HostFn::VisitInt,
                vec![warpspec_lir::ir::Expr {
                    kind: warpspec_lir::ir::ExprKind::Int(1),
                    ty: Ty::Int(Int::I64),
                }],
            ),
            ty: Ty::Unit,
        })];
        pt.init = vec![((0, 0), vec![warpspec_lir::ir::VisitOp::Int(7)])];
    }
    let ws_c_emitted = emit_rust_with(
        &ws_c_mod,
        &RustOptions {
            emit_abi_helpers: true,
            ..RustOptions::default()
        },
    )
    .expect("emit with ws_sink/ws_v/p/j constants, ABI helpers, and trace");
    let ws_c_rs = dir.join("ws_param_const.rs");
    let ws_c_rlib = dir.join("libws_param_const.rlib");
    std::fs::write(&ws_c_rs, &ws_c_emitted.code).unwrap();
    compile_lib(&ws_c_rs, &ws_c_rlib, &["-C", "overflow-checks=on"])
        .expect("ws_sink/ws_v/p/j constants do not collide with any generated parameter bindings");

    // Non-canonical trace decoder helper name (`decode_helper`) must be rejected by `emit_rust`
    // so emitted trace modules always round-trip through `lower_checking_pruned`.
    let mut bad_trace_name = ws_c_mod.clone();
    if let Some(Ok(pt)) = &mut bad_trace_name.pruned_trace {
        let mut extra = pt.funcs[0].clone();
        extra.name = "decode_helper".into();
        pt.funcs.push(extra);
    }
    assert!(
        emit_rust(&bad_trace_name).is_err(),
        "emit_rust must reject non-canonical trace decoder names"
    );

    // `live::state` delegating to `live::init` emits a defined `m_live_init` in CUDA C++.
    let live_call_init_src = live_const_src.replace(
        "pub fn state(_s: &State, _init: bool, out: &mut [u64; 1]) -> u32 {\n        out[0] = helper([0u64; STATE_ATOMS]);\n        0\n    }",
        "pub fn init(_s: &State, out: &mut [u64; 1]) -> u32 {\n        out[0] = helper([0u64; STATE_ATOMS]);\n        0\n    }\n    pub fn state(s: &State, _init: bool, out: &mut [u64; 1]) -> u32 {\n        init(s, out)\n    }",
    );
    let lci_mod = lower(&live_call_init_src).expect("live::state calling live::init lowers");
    let lci_cuda = warpspec_lir::emit(&lci_mod, warpspec_lir::Dialect::Cuda)
        .expect("emit CUDA with live_init");
    assert!(
        lci_cuda.matches("m_live_init(").count() >= 3,
        "CUDA must declare, define, and call m_live_init when called by live_state:\n{lci_cuda}"
    );
    // Top-level constant named `live_init` colliding with reachable `live_init` is refused by CUDA.
    let mut lci_const_clash = lci_mod.clone();
    lci_const_clash.consts.push(warpspec_lir::ir::Const {
        name: "live_init".into(),
        ty: Ty::Int(Int::U64),
        value: warpspec_lir::ir::ConstVal::Int(7),
    });
    assert!(
        warpspec_lir::emit(&lci_const_clash, warpspec_lir::Dialect::Cuda).is_err(),
        "CUDA must reject constant `live_init` colliding with reachable `live_init` function"
    );
    // `PrunedTrace` with only `u0` and no `pruned_var` is refused by `emit_rust`.
    let mut no_pv_trace = ws_c_mod.clone();
    if let Some(Ok(pt)) = &mut no_pv_trace.pruned_trace {
        pt.funcs[0].name = "u0".into();
    }
    assert!(
        emit_rust(&no_pv_trace).is_err(),
        "emit_rust must reject PrunedTrace missing pruned_var"
    );
    // `live_tableau` with `meta.view == false` is refused by `emit_rust` even when all calls
    // inside `live_state` target `live_tableau` directly.
    let mut lci_tableau = lci_mod.clone();
    if let Liveness::Lowered(live) = &mut lci_tableau.live {
        for f in &mut live.funcs {
            if f.name == "live_init" {
                f.name = "live_tableau".into();
            } else if f.name == "live_state" {
                for s in &mut f.body.stmts {
                    if let warpspec_lir::ir::Stmt::Return(Some(warpspec_lir::ir::Expr {
                        kind: warpspec_lir::ir::ExprKind::Call { func, .. },
                        ..
                    })) = s
                    {
                        *func = "live_tableau".into();
                    }
                }
            }
        }
    }
    let tab_err = emit_rust(&lci_tableau)
        .expect_err("emit_rust must reject live_tableau when meta.view is false")
        .reason;
    assert!(
        tab_err.contains("live_tableau requires meta.view"),
        "expected live_tableau guard error, got: {tab_err}"
    );

    // Top-level function calling a liveness helper (`live_init`) is refused by `emit_rust`
    // instead of emitting an unresolved bare call.
    let mut top_calls_live = lci_mod.clone();
    let mut probe_fn = match &top_calls_live.live {
        Liveness::Lowered(live) => live
            .funcs
            .iter()
            .find(|f| f.name == "live_state")
            .unwrap()
            .clone(),
        _ => unreachable!(),
    };
    probe_fn.name = "probe_top_live".into();
    top_calls_live.funcs.push(probe_fn);
    assert!(
        emit_rust(&top_calls_live).is_err(),
        "emit_rust must reject top-level function calling liveness helper live_init"
    );

    // Top-level `pruned_0` helper without `pruned_checks && pruned_lowered` is rejected by
    // `ModuleBuilder::finish` so round-tripping cannot silently flip `meta.pruned_checks`.
    let mut mb_sneaky_pruned = ModuleBuilder::new();
    mb_sneaky_pruned
        .set_init(1, vec![0], 1)
        .set_check_deadlock(false);
    mb_sneaky_pruned
        .func("pruned_0", Ty::Int(Int::U32), false, |fb| {
            fb.body().ret(TypedVal::lit(0u32))
        })
        .unwrap();
    assert!(
        mb_sneaky_pruned.finish().is_err(),
        "builder must reject top-level pruned_0 when pruned_checks is false"
    );

    // Unit-valued expression block inside `trace::pruned_var` (`let _: () = { v.int(0); v.int(1) };`)
    // yields `()` cleanly and visits all values without aborting replay.
    let trace_unit_blk_src = ts_emitted.code.replace(
        "ws_v.int(super::init_pruned_var());",
        "let _: () = { ws_v.int(0i64); ws_v.int(1i64) }; ws_v.int(2i64);",
    );
    let tub_mod =
        lower_checking_pruned(&trace_unit_blk_src).expect("trace unit block lowers cleanly");
    let tub_dec = warpspec_lir::pruned::Decoder::new(&tub_mod).expect("trace decoder builds");
    let ops = tub_dec
        .successor_var(&[0u64], 0, &[0u64], 0)
        .expect("trace unit block replays without aborting");
    assert_eq!(ops.len(), 3, "expected all three VisitInt ops, got {ops:?}");
    assert_eq!(
        ns_it.call("discarded_unit_block", &mut [], None).unwrap(),
        Value::Unit
    );
    assert_eq!(
        ns_it.call("bound_unit_block", &mut [], None).unwrap(),
        Value::Unit
    );

    // Local `const bit: fn() -> u64 = set_bit;` inside `mod live` must shadow top-level `fn bit()`
    // instead of silently calling the outer function.
    let live_const_fn_shadow_src = live_const_src
        .replace(
            "pub fn invariants_hold(_s: &State) -> u32 { 0 }",
            "pub fn invariants_hold(_s: &State) -> u32 { 0 }\npub fn bit() -> u64 { 0 }\npub fn set_bit() -> u64 { 1 }",
        )
        .replace(
            "pub const ON: bool = true;",
            "pub const ON: bool = true;\n    pub const bit: fn() -> u64 = set_bit;",
        )
        .replace(
            "if ON { (arr.len() + wide.len()) as u64 } else { 99 }",
            "bit()",
        );
    assert!(
        matches!(
            lower(&live_const_fn_shadow_src).expect("safety lowers").live,
            Liveness::Unsupported(ref why) if why.contains("bit")
        ),
        "live local const shadowing top-level fn must not silently call top-level fn"
    );

    // Top-level `fn TABLEAU_ATOMS() -> u64 { 1 }` remains callable from `mod live` via
    // `use super::*` when `live::TABLEAU_ATOMS` is not declared.
    let live_tableau_fn_src = live_const_src
        .replace(
            "pub fn invariants_hold(_s: &State) -> u32 { 0 }",
            "pub fn invariants_hold(_s: &State) -> u32 { 0 }\npub fn TABLEAU_ATOMS() -> u64 { 1 }",
        )
        .replace(
            "if ON { (arr.len() + wide.len()) as u64 } else { 99 }",
            "TABLEAU_ATOMS()",
        );
    let ltf_mod = lower(&live_tableau_fn_src).expect("top-level TABLEAU_ATOMS fn lowers");
    assert!(matches!(ltf_mod.live, Liveness::Lowered(_)));

    // Non-usize/u64 `STEP_ATOMS: u8 = 0` inside `mod live` must be rejected instead of silently
    // widening arithmetic to `u64`.
    let narrow_step_atoms_src = live_const_src.replace(
        "pub const STEP_ATOMS: usize = 0;",
        "pub const STEP_ATOMS: u8 = 0;",
    );
    assert!(
        matches!(
            lower(&narrow_step_atoms_src).expect("safety lowers").live,
            Liveness::Unsupported(ref why) if why.contains("STEP_ATOMS")
        ),
        "STEP_ATOMS with non-usize/u64 type must be rejected"
    );

    // Neither `lir::c::emit` nor `Interp::new` may bind a live-only `invariants_hold` as the safety check.
    let mut mb_live_only_inv = ModuleBuilder::new();
    mb_live_only_inv
        .set_init(1, vec![0], 1)
        .set_check_deadlock(false);
    mb_live_only_inv.add_u64_const("W", 1).unwrap();
    mb_live_only_inv
        .add_bool_const("CHECK_DEADLOCK", false)
        .unwrap();
    mb_live_only_inv
        .func("successors", Ty::Int(Int::U32), true, |fb| {
            let _s = fb.param("s", state_ty.clone(), Pass::Ref)?;
            fb.body().ret(TypedVal::lit(0u32))
        })
        .unwrap();
    mb_live_only_inv
        .func("fingerprint", Ty::Int(Int::U64), false, |fb| {
            let s = fb.param("s", state_ty.clone(), Pass::Ref)?;
            let w = s.get().index(StagedVal::u64(0))?;
            fb.body().ret(w)
        })
        .unwrap();
    let mut loi_tables = BTreeMap::new();
    loi_tables.insert("atom_names".into(), Table::List(vec![]));
    loi_tables.insert("fair".into(), Table::List(vec![]));
    loi_tables.insert("init".into(), Table::List(vec![]));
    loi_tables.insert("action".into(), Table::List(vec![]));
    loi_tables.insert("checks".into(), Table::List(vec![]));
    loi_tables.insert("solutions".into(), Table::List(vec![]));
    mb_live_only_inv
        .build_live(0, 0, loi_tables, |lb| {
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
            lb.func("live_helper", Ty::Int(Int::U32), |fb| {
                let _s = fb.param("s", state_ty.clone(), Pass::Ref)?;
                fb.body().ret(TypedVal::lit(0u32))
            })
        })
        .unwrap();
    let mut loi_mod = mb_live_only_inv.finish().unwrap();
    if let Liveness::Lowered(live) = &mut loi_mod.live {
        live.funcs[2].name = "invariants_hold".into();
    }
    assert!(
        warpspec_lir::emit(&loi_mod, warpspec_lir::Dialect::Cuda).is_err(),
        "live-only invariants_hold must not satisfy GPU safety entry points"
    );
    assert!(
        Interp::new(&loi_mod).is_err(),
        "live-only invariants_hold must be rejected by Interp::new"
    );

    // Top-level `fn live_step_fault` colliding with `mod live { fn step_fault }` must be refused.
    let hook_col_src = live_const_src
        .replace(
            "pub fn fingerprint(s: &State) -> u64 { s[0] }",
            "pub fn fingerprint(s: &State) -> u64 { s[0] }\npub fn live_step_fault(_s: &State, _t: &State, _k: u32) -> u32 { 0 }",
        )
        .replace(
            "pub fn step(_s: &State, _t: &State, _real: bool, out: &mut [u64; 1]) -> u32 { let _ = out; 0 }",
            "pub fn step(_s: &State, _t: &State, _real: bool, out: &mut [u64; 1]) -> u32 { let _ = out; 0 }\n    pub fn step_fault(_s: &State, _t: &State, _k: u32) -> u32 { 1 }",
        );
    let hc_mod = lower(&hook_col_src).expect("outer lowers");
    assert!(
        matches!(hc_mod.live, Liveness::Unsupported(_)),
        "live::step_fault colliding with top-level live_step_fault must be rejected"
    );

    // Projected snapshot `&{ x }[0]` lowered through `warpspec_lir::lower` preserves snapshot value.
    let proj_src = r#"
pub const W: usize = 1;
pub type State = [u64; W];
pub trait Sink { fn generated(&mut self); fn emit(&mut self, s: &State); fn overflow(&mut self); fn pruned(&mut self, c: u32); }
pub const INIT: [State; 1] = [[0]];
pub const INIT_GENERATED: u64 = 1;
pub const CHECK_DEADLOCK: bool = false;
pub const INVARIANT_NAMES: &[&str] = &[];
pub const INV_EVAL_ERROR: u32 = 1 << 30;
pub const INV_OVERFLOW: u32 = 1 << 29;
pub fn successors<S: Sink>(_s: &State, _sink: &mut S) -> u32 { 0 }
pub fn invariants_hold(_s: &State) -> u32 { 0 }
pub fn fingerprint(s: &State) -> u64 { s[0] }
fn read_after_write(snap: &u32, dst: &mut [u32; 2]) -> u32 {
    dst[0] = 42;
    (*snap) * 100 + dst[0]
}
pub fn proj_snap() -> u32 {
    let mut x: [u32; 2] = [7, 9];
    read_after_write(&{ x }[0], &mut x)
}
"#;
    let proj_mod = lower(proj_src).expect("lower projected snapshot");
    let proj_it = Interp::new(&proj_mod).expect("interp projected snapshot");
    assert_eq!(
        proj_it.call("proj_snap", &mut [], None).unwrap().bits(),
        Some(742),
        "&{{ x }}[0] must snapshot x[0] == 7 before dst[0] = 42"
    );

    // 3. `Liveness::Unsupported` is refused by default emission, and allowed when
    //    `emit_live_module: false`.
    let mut unsup = m.clone();
    unsup.live = Liveness::Unsupported("cannot lower temporal atom".into());
    assert!(emit_rust(&unsup).is_err());
    let safety_only = emit_rust_with(
        &unsup,
        &RustOptions {
            emit_live_module: false,
            ..RustOptions::default()
        },
    )
    .expect("safety-only emission succeeds");
    assert!(!safety_only.features.uses_live);

    // 3b. `PrunedTrace` with `VisitHandle` requires `fn handle(&mut self, h: u32);` (no default
    //     no-op) and updates `features.widest_int` from `PrunedTrace::funcs`.
    let mut handle_mb = ModuleBuilder::new();
    handle_mb
        .func("pruned_var", Ty::Unit, false, |fb| {
            let wide = fb.param_typed::<u128>("wide", Pass::Value)?;
            let mut b = fb.body();
            b.host_stmt(
                HostFn::VisitHandle,
                vec![wide.get().cast::<u32>().into_val()],
            )?;
            b.ret_unit()
        })
        .unwrap();
    let handle_fn = handle_mb.finish().unwrap().funcs.pop().unwrap();
    let mut with_handle = m.clone();
    with_handle.pruned_trace = Some(Ok(warpspec_lir::ir::PrunedTrace {
        funcs: vec![handle_fn],
        strings: vec![],
        init: vec![],
    }));
    let emitted_handle =
        emit_rust_with(&with_handle, &RustOptions::default()).expect("emit handle");
    assert!(emitted_handle.features.uses_pruned_trace);
    assert_eq!(emitted_handle.features.widest_int, 128);
    assert!(
        emitted_handle
            .code
            .contains("fn handle(&mut self, h: u32);"),
        "expected required Visit::handle signature without default body"
    );
    assert!(
        !emitted_handle
            .code
            .contains("fn handle(&mut self, _h: u32) {}"),
        "Visit::handle must not have a silent no-op default"
    );

    // 3c. `pruned_checks=true, pruned_lowered=false` is refused by default, allowed with
    //     `allow_skipped_pruned_checks: true`.
    let pruned_skipped = lower(&model_src("trace_pruned")).expect("lower trace_pruned");
    assert!(pruned_skipped.meta.pruned_checks && !pruned_skipped.meta.pruned_lowered);
    assert!(emit_rust(&pruned_skipped).is_err());
    assert!(
        emit_rust_with(
            &pruned_skipped,
            &RustOptions {
                allow_skipped_pruned_checks: true,
                ..RustOptions::default()
            }
        )
        .is_ok()
    );

    // 4. `lower_checking_pruned -> emit_rust -> lower_checking_pruned` round-trip preserves
    //    `PrunedTrace` decoders and decodes identical `VisitOp`s!
    for name in ["trace_pruned", "trace_pruned_init"] {
        let orig = lower_checking_pruned(&model_src(name)).expect("lower_checking_pruned");
        let emitted_pt = emit_rust_with(&orig, &RustOptions::default()).expect("emit with trace");
        assert!(emitted_pt.features.uses_pruned_trace, "{name}");

        let rs_path = dir.join(format!("{name}_pt.rs"));
        let rlib_path = dir.join(format!("lib{name}_pt.rlib"));
        std::fs::write(&rs_path, &emitted_pt.code).unwrap();
        compile_lib(&rs_path, &rlib_path, &["-C", "overflow-checks=on"])
            .unwrap_or_else(|e| panic!("{name}: emitted pruned trace failed rustc:\n{e}"));

        let rt = lower_checking_pruned(&emitted_pt.code)
            .unwrap_or_else(|e| panic!("{name}: round-trip lower_checking_pruned failed: {e}"));
        let d_orig = warpspec_lir::pruned::Decoder::new(&orig).expect("orig decoder");
        let d_rt = warpspec_lir::pruned::Decoder::new(&rt).expect("rt decoder");
        assert_eq!(orig.meta.init_pruned, rt.meta.init_pruned, "{name}");
        for j in 0..orig.meta.init_pruned.len() {
            assert_eq!(
                d_orig.init_var(j, 0),
                d_rt.init_var(j, 0),
                "{name} init {j}"
            );
        }
        if let Some(first) = orig.meta.init.chunks(orig.meta.words as usize).next() {
            assert_eq!(
                d_orig.successor_var(first, 0, &[0], 0),
                d_rt.successor_var(first, 0, &[0], 0),
                "{name} succ"
            );
        }
    }

    let _ = std::fs::remove_dir_all(&dir);
}
