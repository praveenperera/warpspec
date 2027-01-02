//! Typed modules emitted as Rust, compiled under strict warnings and compared to TLC and the interpreter

#[path = "support/pipeline_fixtures.rs"]
pub mod fixtures;

use std::collections::{BTreeSet, HashSet};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command;

#[path = "../../../tests/support/pipeline.rs"]
mod pipeline;
use fixtures::{module, probe};
use warpspec_lir::build::{ModuleBuilder, StagedVal, TypedVal, abi};
use warpspec_lir::interp::{self, Interp, Value};
use warpspec_lir::ir::{ArenaFn, BinOp, HostFn, Int, Liveness, Module, Pass, SinkProtocol, Ty};
use warpspec_lir::traced::{Event, TraceWalk};
use warpspec_lir::{CheckCoverage, MissingChecks, PrunedChecks, PrunedCodes};
use warpspec_lir::{
    ProbeModule, RunnerSource, RustOptions, VerifiedModule, emit_runner, emit_rust, emit_rust_with,
    verify, verify_probe,
};

/// `m` verified, as the emitter takes it
fn verified(m: Module) -> ProbeModule {
    verify_probe(m).unwrap_or_else(|e| panic!("verify: {e}"))
}

/// Whether the verifier or the emitter under `opts` refuses `m`
fn refused_with(m: Module, opts: &RustOptions) -> bool {
    verify_probe(m)
        .ok()
        .is_none_or(|v| emit_rust_with(&v, opts).is_err())
}

/// Whether the verifier or the emitter refuses `m`
fn refused(m: Module) -> bool {
    refused_with(m, &RustOptions::default())
}

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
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
fn diverging_statements_end_non_unit_functions_and_value_blocks() {
    let mut m = ModuleBuilder::new(CheckCoverage::UNPRUNED);
    let word = Ty::Int(Int::U32);
    m.func("choose", word.clone(), false, |f| {
        let x = f.param("x", word.clone(), Pass::Value)?;
        let mut b = f.body();
        b.if_else(
            x.get().eq(StagedVal::u32(0))?,
            |b| {
                b.block(|b| b.ret(x.get()))?;
                b.assign_local(&x, StagedVal::u32(10))
            },
            |b| b.infinite_loop(|b| b.ret(StagedVal::u32(1))),
        )?;
        b.assign_local(&x, StagedVal::u32(11))
    })
    .unwrap();
    m.func("dispatch", word.clone(), false, |f| {
        let x = f.param("x", word.clone(), Pass::Value)?;
        let mut b = f.body();
        let value = b.expr_block(word.clone(), |b, label| {
            b.switch(x.get(), |s| {
                s.arm(&[0], |b| {
                    b.exit_val(label, StagedVal::u32(2))?;
                    b.assign_local(&x, StagedVal::u32(12))
                })?;
                s.default(|b| b.exit_val(label, StagedVal::u32(3)))
            })?;
            b.assign_local(&x, StagedVal::u32(13))
        })?;
        b.ret(value)?;
        b.assign_local(&x, StagedVal::u32(14))
    })
    .unwrap();
    m.func("spin", word.clone(), false, |f| {
        let mut b = f.body();
        let x = b.let_val("x", StagedVal::u32(0))?;
        b.labeled(|b, label| {
            b.infinite_loop(|b| {
                b.expr_stmt(x.get())?;
                b.continue_loop()?;
                b.break_loop()
            })?;
            // the only use of this label is unreachable
            b.exit_unit(label)
        })?;
        b.assign_local(&x, StagedVal::u32(16))
    })
    .unwrap();
    m.func("fallthrough", word, false, |f| {
        let mut b = f.body();
        let x = b.let_val("x", StagedVal::u32(4))?;
        b.infinite_loop(|b| {
            b.break_loop()?;
            b.assign_local(&x, StagedVal::u32(17))
        })?;
        b.labeled(|b, label| {
            b.infinite_loop(|b| b.exit_unit(label))?;
            b.assign_local(&x, StagedVal::u32(18))
        })?;
        b.ret(x.get())
    })
    .unwrap();

    // keep unreachable_code, unused_mut and unused_labels fatal
    let opts = RustOptions {
        crate_attrs: false,
        ..RustOptions::default()
    };
    let mut code = emit_rust_with(&verified(m.finish().unwrap()), &opts)
        .unwrap()
        .code;
    code.push_str(
        r#"
fn main() {
    println!("{:?}", (choose(0), choose(8), dispatch(0), dispatch(8), fallthrough()));
}
"#,
    );
    let dir = scratch("diverging");
    let src = dir.join("main.rs");
    std::fs::write(&src, code).unwrap();
    assert_eq!(
        compile_and_run_bin(&src, &dir.join("run"), &[]),
        "(0, 1, 2, 3, 4)\n"
    );
}

#[test]
fn only_reachable_pruned_calls_require_pruned_metadata() {
    use warpspec_lir::build::BuildError;

    let build = |both_return| {
        let mut m = ModuleBuilder::new(CheckCoverage::UNPRUNED);
        m.set_init(1, vec![0], 1);
        m.func("visit", Ty::Int(Int::U32), true, |f| {
            let cond = f.param("cond", Ty::Bool, Pass::Value)?;
            let mut b = f.body();
            b.if_else(
                cond.get(),
                |b| b.ret(StagedVal::u32(0)),
                |b| {
                    if both_return {
                        b.ret(StagedVal::u32(1))
                    } else {
                        Ok(())
                    }
                },
            )?;
            b.sink_pruned(StagedVal::u32(1))?;
            b.ret(StagedVal::u32(2))
        })
        .unwrap();
        m.finish()
    };
    assert!(matches!(build(false), Err(BuildError::InvalidMeta(_))));
    let module = verified(build(true).unwrap());
    assert_eq!(module.meta.checks, CheckCoverage::UNPRUNED);
    let code = emit_rust(&module).unwrap();
    let dir = scratch("dead-pruned");
    let src = dir.join("lib.rs");
    std::fs::write(&src, code).unwrap();
    compile_lib(&src, &dir.join("lib.rlib"), &[]).unwrap();
}

#[test]
fn every_checked_in_model_emits_warning_free_rust() {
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
                    let m = match fixtures::try_probe(name) {
                        Ok(m) if m.meta.checks.needs_pruned_checks() => {
                            // A verdict module never skips pruned-state checks, so a pruned
                            // invariant failure can never silently become a pass.
                            if verify(m.into_module()).is_ok() {
                                return Some(format!(
                                    "{name}: verify must refuse a module without its pruned checks"
                                ));
                            }
                            fixtures::try_module(name).map(Into::into)
                        }
                        probe => probe,
                    };
                    let m = match m {
                        Ok(m) => m,
                        Err(e) => return Some(format!("{name}: {e}")),
                    };
                    let opts = RustOptions {
                        // Some checked-in pruned models have trace decoders outside the subset.
                        emit_pruned_trace: matches!(m.pruned_trace, Some(Ok(_))),
                        ..RustOptions::default()
                    };
                    let emitted = match emit_rust_with(&m, &opts) {
                        Ok(e) => e,
                        Err(e) => return Some(format!("{name}: emit_rust failed: {e}")),
                    };
                    if !emitted.features.sinks.contains(&SinkProtocol::Search) {
                        return Some(format!("{name}: expected the search sink"));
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
        let m = module(name);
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
    let m = module("live_counter");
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
        let m = module(name);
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
    let mut mb = ModuleBuilder::new(CheckCoverage::UNPRUNED);
    mb.func("exercise_ext", Ty::Int(Int::I64), false, |fb| {
        let x = fb.param_typed::<i64>("x", Pass::Value)?;
        let mut b = fb.body();
        let lvl = b.let_val("lvl", StagedVal::host(HostFn::Level, vec![])?)?;
        let tok = b.let_val(
            "tok",
            StagedVal::host(
                HostFn::PrBegin,
                vec![StagedVal::bool(true), StagedVal::u64(1), StagedVal::u64(0)],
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
    assert!(refused(m.clone()));

    let opts = RustOptions {
        crate_attrs: false,
        visit_module: Some("visit".into()),
        ..RustOptions::default()
    };
    let emitted = emit_rust_with(&verified(m.clone()), &opts).expect("emit with visit_module");
    assert!(!emitted.features.sinks.contains(&SinkProtocol::Search));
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
    pub fn pr_begin(_on: bool, fx: u64, at: u64) -> u64 {{ fx + at + 10 }}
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
    let mut mb = ModuleBuilder::new(CheckCoverage::UNPRUNED);
    mb.set_init(1, vec![0], 1)
        .set_check_deadlock(false)
        .set_invariants(
            vec![
                "Inv\"quote\\slash\nline\t\r\0*/unicode_λ".into(),
                "Plain".into(),
            ],
            false,
        );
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

    use warpspec_lir::ir::InitStop;
    let mut m = mb.finish().unwrap();
    for stop in [
        InitStop::eval("bad \"init\" \\ \n text").unwrap(),
        InitStop::constraint("bad 'constraint' \t \0").unwrap(),
    ] {
        let (name, message): (&str, &str) = match &stop {
            InitStop::Eval(why) | InitStop::Generation { message: why, .. } => {
                ("INIT_EVAL_ERROR", why)
            }
            InitStop::Constraint(why) => ("INIT_CONSTRAINT_ERROR", why),
            InitStop::View => unreachable!(),
        };
        m.meta.init_stop = Some(stop.clone());
        let it = Interp::new(&m).unwrap();
        let emitted = emit_rust_with(
            &verified(m.clone()),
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
    assert_eq!(m::{name}, {message:?});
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
}

#[test]
fn emitted_rust_hygiene_wide_nested_arrays_ref_snapshots_live_shadowing() {
    use std::collections::BTreeMap;
    use warpspec_lir::build::{StagedArg, TypedVal};
    use warpspec_lir::ir::Table;

    // 1. Wide-tuple comparison with user local literally named `ws_ca0`, plus nested array
    //    `[[T; 1]; 2]` over a 13-tuple `T` differing only in row 1, plus `Arg::Value` passed
    //    to `Pass::Ref` alongside `&mut` on the same local (`take(snapshot, bump(&mut x))`).
    let t13 = Ty::Tuple(vec![Ty::Int(Int::U32); 13]);
    let row_ty = Ty::Array(Box::new(t13.clone()), 1);
    let mat_ty = Ty::Array(Box::new(row_ty.clone()), 2);

    let mut mb = ModuleBuilder::new(CheckCoverage::UNPRUNED);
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
    //    and entry points for the executable Rust oracle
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
        &verified(m.clone()),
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

    // wire decoding preserves the distinction between top-level and live helpers
    let mut rt_mb = ModuleBuilder::new(CheckCoverage::UNPRUNED);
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
    let standalone = emit_rust(&verified(rt_src_mod.clone())).expect("standalone emit");
    let rt_live = warpspec_lir::wire::from_str(
        &warpspec_lir::wire::to_string(&rt_src_mod, &standalone).unwrap(),
        &standalone,
    )
    .unwrap();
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
    assert!(refused(bad_meta.clone()));
    let mut bad_ig = rt_src_mod.clone();
    bad_ig.consts.push(warpspec_lir::ir::Const {
        name: "INIT_GENERATED".into(),
        ty: Ty::Int(Int::U64),
        value: warpspec_lir::ir::ConstVal::Int(99),
    });
    assert!(refused(bad_ig.clone()));
    // Disabling `emit_meta_consts` must still validate explicit constants against `Meta`.
    assert!(refused_with(
        bad_ig.clone(),
        &RustOptions {
            emit_meta_consts: false,
            ..RustOptions::default()
        }
    ));
    let mut with_intern = rt_src_mod.clone();
    with_intern.intern = Some(warpspec_lir::ir::Intern::default());
    assert!(refused(with_intern.clone()));
    assert!(
        emit_rust_with(
            &verified(with_intern.clone()),
            &RustOptions {
                allow_omitted_intern: true,
                ..RustOptions::default()
            }
        )
        .is_ok()
    );

    // Overlapping array mutable borrows rejected cleanly; disjoint tuple borrows accepted & compile.
    let mut mb_borrow = ModuleBuilder::new(CheckCoverage::UNPRUNED);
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
    assert!(refused(raw_borrow_mod.clone()));

    let mut mb_tup_split = ModuleBuilder::new(CheckCoverage::UNPRUNED);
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
    let tup_code =
        emit_rust(&verified(mb_tup_split.finish().unwrap())).expect("disjoint tuple borrows emit");
    let tup_rs = dir.join("tup_split.rs");
    let tup_rlib = dir.join("libtup_split.rlib");
    std::fs::write(&tup_rs, &tup_code).unwrap();
    compile_lib(&tup_rs, &tup_rlib, &["-C", "overflow-checks=on"])
        .expect("disjoint tuple compiles");

    // Dynamic-index array-of-tuples disjoint field borrows (`&mut a[i].0, &mut a[j].1`) are
    // valid Rust and must be accepted, whereas mutable-then-snapshot (`f(&mut x, &{ x })`)
    // causes E0503 in rustc and must be rejected cleanly.
    let mut mb_arr_tup = ModuleBuilder::new(CheckCoverage::UNPRUNED);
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
    let arr_tup_code = emit_rust(&verified(mb_arr_tup.finish().unwrap()))
        .expect("dynamic array-of-tuple disjoint fields");
    let arr_tup_rs = dir.join("arr_tup_split.rs");
    let arr_tup_rlib = dir.join("libarr_tup_split.rlib");
    std::fs::write(&arr_tup_rs, &arr_tup_code).unwrap();
    compile_lib(&arr_tup_rs, &arr_tup_rlib, &["-C", "overflow-checks=on"])
        .expect("dynamic array-of-tuple compiles");

    let mut mb_mut_then_snap = ModuleBuilder::new(CheckCoverage::UNPRUNED);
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
    let mut mb_idx_mut = ModuleBuilder::new(CheckCoverage::UNPRUNED);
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
    let mut mb_alias_mut = ModuleBuilder::new(CheckCoverage::UNPRUNED);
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

    // Parameter named `ON` in `live_state`, outer `const state: u64` shadowed by `live::state`,
    // top-level fn `ON()` shadowed by `live::ON`, `live::slot_of` alongside `emit_abi_helpers`,
    // and `camelCase` function name all emit warning-free Rust under `-D warnings`.
    let mut mb_live_param = ModuleBuilder::new(CheckCoverage::UNPRUNED);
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
        &verified(lp_mod.clone()),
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
    assert!(refused(raw_bare_live.clone()));

    // both the builder and emitter reserve these names for the model ABI
    let mut mb_slot = ModuleBuilder::new(CheckCoverage::UNPRUNED);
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
    assert!(refused(raw_slot_mod.clone()));

    // Alias parent borrow conflict: `let r = &mut x; swap2(&mut x.0, &mut r.1)` must be rejected.
    let mut mb_parent_alias = ModuleBuilder::new(CheckCoverage::UNPRUNED);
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
    let mut mb_nested_reborrow = ModuleBuilder::new(CheckCoverage::UNPRUNED);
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
    let nr_code = emit_rust(&verified(mb_nested_reborrow.finish().unwrap()))
        .expect("nested disjoint reborrow emits cleanly");
    let nr_rs = dir.join("nested_reborrow.rs");
    let nr_rlib = dir.join("libnested_reborrow.rlib");
    std::fs::write(&nr_rs, &nr_code).unwrap();
    compile_lib(&nr_rs, &nr_rlib, &["-C", "overflow-checks=on"])
        .expect("nested disjoint reborrow compiles cleanly");

    // 3b. `PrunedTrace` with `VisitHandle` requires `fn handle(&mut self, h: u32);` (no default
    //     no-op) and updates `features.widest_int` from `PrunedTrace::funcs`.
    let mut handle_mb = ModuleBuilder::new(CheckCoverage::UNPRUNED);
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
    with_handle.intern = Some(warpspec_lir::ir::Intern {
        order: vec![],
        seed: vec![],
        seed_strs: vec![],
        lazies: vec![],
        perms: vec![],
    });
    with_handle.pruned_trace = Some(Ok(warpspec_lir::ir::PrunedTrace {
        funcs: vec![handle_fn],
        strings: vec![],
        init: vec![],
    }));
    let emitted_handle = emit_rust_with(
        &verified(with_handle.clone()),
        &RustOptions {
            allow_omitted_intern: true,
            ..RustOptions::default()
        },
    )
    .expect("emit handle");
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

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn emitted_rust_pruned_round_trip() {
    let dir = scratch("pruned-round-trip");
    // only a probe may omit checks on discarded states
    let pruned_skipped = probe("trace_pruned");
    assert_eq!(
        pruned_skipped.meta.checks,
        CheckCoverage::Incomplete(MissingChecks::Pruned)
    );
    assert_eq!(
        verify(pruned_skipped.clone().into_module()).unwrap_err(),
        warpspec_lir::VerifyError::DroppedPrunedChecks
    );
    assert!(emit_rust(&pruned_skipped).is_ok());

    // compare visitor output before and after serialization
    for name in ["trace_pruned", "trace_pruned_init"] {
        let orig = module(name);
        let emitted_pt = emit_rust_with(&orig, &RustOptions::default()).expect("emit with trace");
        assert!(emitted_pt.features.uses_pruned_trace, "{name}");
        assert!(emitted_pt.pruned_trace.is_none());
        for emit_pruned_trace in [true, false] {
            let result = emit_rust_with(
                &orig,
                &RustOptions {
                    emit_pruned_trace,
                    detach_pruned_trace: true,
                    ..RustOptions::default()
                },
            )
            .unwrap();
            assert_eq!(result.features.uses_pruned_trace, emit_pruned_trace);
            assert_eq!(result.pruned_trace.is_some(), emit_pruned_trace);
        }

        let rs_path = dir.join(format!("{name}_pt.rs"));
        let rlib_path = dir.join(format!("lib{name}_pt.rlib"));
        std::fs::write(&rs_path, &emitted_pt.code).unwrap();
        compile_lib(&rs_path, &rlib_path, &["-C", "overflow-checks=on"])
            .unwrap_or_else(|e| panic!("{name}: emitted pruned trace failed rustc:\n{e}"));

        let rt = warpspec_lir::wire::from_str(
            &warpspec_lir::wire::to_string(&orig, &emitted_pt.code).unwrap(),
            &emitted_pt.code,
        )
        .unwrap();
        let d_orig = warpspec_lir::pruned::Decoder::new(&orig).expect("orig decoder");
        let d_rt = warpspec_lir::pruned::Decoder::new(&rt).expect("rt decoder");
        assert_eq!(orig.meta.checks, rt.meta.checks, "{name}");
        for j in 0..orig
            .meta
            .checks
            .pruned_codes()
            .map_or(0, |codes| codes.init.len())
        {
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

/// Writes each trace event a walk hands it as a line, and stops the walk at the first when
/// `stop` is set
struct TraceLines {
    out: String,
    stop: bool,
    /// The kept successors, for a search that reaches the states to compare on
    kept: Vec<Vec<u64>>,
}

fn hex_words(ws: &[u64]) -> String {
    ws.iter().map(|w| format!(" {w:x}")).collect()
}

impl interp::Sink for TraceLines {
    fn generated(&mut self) {}
    fn overflow(&mut self) {}
    fn emit(&mut self, _: Value) {}
    fn pruned(&mut self, _: u32) {}

    fn trace(&mut self, ev: Event<'_>) -> Result<bool, interp::Error> {
        match ev {
            Event::Kept {
                slot,
                copies,
                state,
            } => {
                writeln!(self.out, "K {slot:x} {copies:x}{}", hex_words(state)).unwrap();
                self.kept.push(state.to_vec());
            }
            Event::Overflow {
                slot,
                site,
                check,
                cursor,
            } => writeln!(self.out, "O {slot:x} {site:x} {check}{}", hex_words(cursor)).unwrap(),
            Event::Pruned { slot, code, cursor } => {
                writeln!(self.out, "P {slot:x} {code:x}{}", hex_words(cursor)).unwrap()
            }
            Event::Build {
                slot,
                copies,
                outcome,
                cursor,
                state,
            } => {
                let (o, code, site) = outcome.operands();
                writeln!(
                    self.out,
                    "B {slot:x} {copies:x} {o:x} {code:x} {site:x}{} /{}",
                    hex_words(cursor),
                    hex_words(state)
                )
                .unwrap()
            }
        }
        Ok(self.stop)
    }
}

/// The interpreter's run of `walk` from `s`: its events, its count, and the kept successors
fn interp_walk(it: &Interp, walk: TraceWalk, s: &[u64], stop: bool) -> (String, Vec<Vec<u64>>) {
    let mut sink = TraceLines {
        out: String::new(),
        stop,
        kept: Vec::new(),
    };
    let state = Value::Array(
        s.iter()
            .map(|&w| Value::Int(Int::U64, i128::from(w)))
            .collect(),
    );
    let n = it
        .call(walk.name(), &mut [state], Some(&mut sink))
        .unwrap_or_else(|e| panic!("{}: {e}", walk.name()))
        .bits()
        .expect("a u32 count");
    writeln!(sink.out, "= {n:x}").unwrap();
    (sink.out, sink.kept)
}

/// Exercise the packed fork boundary directly. The TLA+ fixture lowers to a cursor over
/// 1,073,741,824 individual bindings from x = 0 or 2. At x = 0, the three
/// loops take 22,566,421,516 interpreter steps
/// (21n³ + 17n² + 17n + 12 for a common bound n), far beyond the default budget.
fn wide_fork_boundary() -> VerifiedModule {
    let mut m = warpspec_gen::fixtures::width(1).into_module();
    m.meta.checks =
        CheckCoverage::Complete(PrunedChecks::Lowered(PrunedCodes::canonical(Vec::new())));
    let state = Ty::Array(Box::new(Ty::Int(Int::U64)), 1);
    let mut b = ModuleBuilder::new(m.meta.checks.clone());
    *b.meta_mut() = m.meta.clone();
    b.func("enabled", state.clone(), false, |f| {
        let s = f.param("s", state.clone(), Pass::Ref)?;
        f.body().ret(StagedVal::fill(
            s.get()
                .index(StagedVal::u64(0))?
                .lt(StagedVal::u64(3))?
                .cast(Int::U64)?,
            1,
        ))
    })
    .unwrap();
    b.func("build", Ty::Int(Int::U32), false, |f| {
        let s = f.param("s", state.clone(), Pass::Ref)?;
        let t = f.param("t", state.clone(), Pass::RefMut)?;
        f.param_typed::<u32>("slot", Pass::Value)?;
        let mut body = f.body();
        let x = TypedVal::<u64>::from_val(s.get().index(StagedVal::u64(0))?)?;
        body.assign(
            t.place().index(StagedVal::u64(0))?,
            x.clone() + TypedVal::lit(1u64),
        )?;
        let outcome = x.clone().eq(TypedVal::lit(2u64)).select(
            TypedVal::lit(warpspec_abi::CONSTRAINED),
            TypedVal::lit(warpspec_abi::BUILT),
        );
        let copies = x.eq(TypedVal::lit(1u64)).select(
            TypedVal::lit(1u32),
            TypedVal::lit(warpspec_abi::MULT_MAX + 1),
        );
        let packed = abi::pack_build(&mut body, outcome, copies)?;
        body.ret(packed)
    })
    .unwrap();
    b.func("pruned", Ty::Int(Int::U32), false, |f| {
        let s = f.param("s", state.clone(), Pass::Ref)?;
        f.param_typed::<u32>("slot", Pass::Value)?;
        f.param("cursor", state.clone(), Pass::Ref)?;
        f.body().ret(
            s.get()
                .index(StagedVal::u64(0))?
                .eq(StagedVal::u64(2))?
                .cast(Int::U32)?,
        )
    })
    .unwrap();
    b.func("successors", Ty::Int(Int::U32), true, |f| {
        let s = f.param("s", state.clone(), Pass::Ref)?;
        let mut body = f.body();
        let x = body.let_val("x", s.get().index(StagedVal::u64(0))?)?;
        body.if_then(x.get().ge(StagedVal::u64(3))?, |b| b.ret(StagedVal::u32(0)))?;
        body.sink_generated()?;
        body.if_then(x.get().lt(StagedVal::u64(2))?, |b| {
            b.sink_emit(StagedVal::fill(x.get().wrapping_add(StagedVal::u64(1))?, 1))
        })?;
        body.if_then(x.get().ne(StagedVal::u64(1))?, |b| {
            let check = b
                .sink_checks_pruned()?
                .and(x.get().eq(StagedVal::u64(2))?)?;
            b.if_else(
                check,
                |b| b.sink_pruned(StagedVal::u32(1)),
                |b| b.sink_overflow(),
            )
        })?;
        body.ret(StagedVal::u32(1))
    })
    .unwrap();
    m.funcs
        .retain(|f| !matches!(f.name.as_str(), "enabled" | "build" | "successors"));
    m.funcs.extend(b.finish().unwrap().funcs);
    verify(m).unwrap()
}

/// Four maximally packed slots and five extra copies produce exactly 2^32 + 1.
fn saturating_trace_count() -> VerifiedModule {
    let mut m = warpspec_gen::fixtures::width(5).into_module();
    let state = Ty::Array(Box::new(Ty::Int(Int::U64)), 5);
    let mut b = ModuleBuilder::new(CheckCoverage::UNPRUNED);
    *b.meta_mut() = m.meta.clone();
    b.func("build", Ty::Int(Int::U32), false, |f| {
        f.param("s", state.clone(), Pass::Ref)?;
        let t = f.param("t", state, Pass::RefMut)?;
        let slot = f.param_typed::<u32>("slot", Pass::Value)?.get();
        let mut body = f.body();
        body.assign(
            t.place().index(slot.clone().cast::<u64>().into_val())?,
            StagedVal::u64(1),
        )?;
        let count = slot
            .eq(TypedVal::lit(4u32))
            .select(TypedVal::lit(5u32), TypedVal::lit(warpspec_abi::MULT_MAX));
        let packed = abi::pack_build(&mut body, TypedVal::lit(warpspec_abi::BUILT), count)?;
        body.ret(packed)
    })
    .unwrap();
    m.funcs.retain(|f| f.name != "build");
    m.funcs.extend(b.finish().unwrap().funcs);
    verify(m).unwrap()
}

/// The trace walks warpspec-lir writes, emitted as Rust and compiled, hand their sink the
/// interpreter's events on every state a short search reaches: kept successors with the
/// copies TLC counts, a build that stops the search with its site, check and cursor, a pruned
/// successor that fails a check with its code and cursor, every build the ordered walk reports
/// with its outcome, code, site, cursor and successor, and the walk's count, under every walk
/// and with a sink that stops the walk at its first event. The models cover family
/// cursors, pruned checks, every ABI fault, a fork past `MULT_MAX` and a count past a u32
#[test]
fn emitted_trace_walks_match_the_interpreter() {
    let dir = scratch("trace-walks");
    let driver = r#"
mod model {
@MODEL@
}

use std::fmt::Write as _;

struct Lines {
    out: String,
    stop: bool,
}

fn hex_words(ws: &[u64]) -> String {
    ws.iter().map(|w| format!(" {w:x}")).collect()
}

impl model::TraceSink for Lines {
    fn trace_kept(&mut self, slot: u32, copies: u32, state: &model::State) -> bool {
        writeln!(self.out, "K {slot:x} {copies:x}{}", hex_words(state)).unwrap();
        self.stop
    }
    fn trace_overflow(&mut self, slot: u32, site: u64, check: bool, cursor: &[u64]) -> bool {
        writeln!(self.out, "O {slot:x} {site:x} {check}{}", hex_words(cursor)).unwrap();
        self.stop
    }
    fn trace_pruned(&mut self, slot: u32, code: u32, cursor: &[u64]) -> bool {
        writeln!(self.out, "P {slot:x} {code:x}{}", hex_words(cursor)).unwrap();
        self.stop
    }
    fn trace_build(&mut self, slot: u32, copies: u32, o: u32, code: u32, site: u64, cursor: &[u64], state: &model::State) -> bool {
        writeln!(self.out, "B {slot:x} {copies:x} {o:x} {code:x} {site:x}{} /{}", hex_words(cursor), hex_words(state)).unwrap();
        self.stop
    }
}

const STATES: &[model::State] = &[@STATES@];
const STOP_MODES: &[bool] = &[@STOP_MODES@];

fn main() {
    let mut out = String::new();
    for s in STATES {
        for &stop in STOP_MODES {
            let mut sink = Lines { out: String::new(), stop };
            let n = model::traced_successors(s, &mut sink);
            writeln!(sink.out, "= {n:x}").unwrap();
            out += &sink.out;
            let mut sink = Lines { out: String::new(), stop };
            let n = model::traced_builds(s, &mut sink);
            writeln!(sink.out, "= {n:x}").unwrap();
            out += &sink.out;
            let mut sink = Lines { out: String::new(), stop };
            let n = model::traced_ordered(s, &mut sink);
            writeln!(sink.out, "= {n:x}").unwrap();
            out += &sink.out;
        }
    }
    print!("{out}");
}
"#;
    let (mut events, mut pruned, mut ordered) = (0, 0, 0);
    for name in [
        "trace_pruned",
        "pruned_family",
        "abi_faults",
        "wide_fork_boundary",
        "saturating_trace_count",
        "trace_hanoi",
        "wide_fork",
        "fork_violation",
        "sum_count",
    ] {
        let m = match name {
            "wide_fork_boundary" => wide_fork_boundary(),
            "saturating_trace_count" => saturating_trace_count(),
            _ => module(name),
        };
        let it = Interp::new(&m)
            .expect("an interpreter")
            .with_stack_budget(1 << 20);
        if name == "saturating_trace_count" {
            let (events, states) = interp_walk(&it, TraceWalk::Builds, &m.meta.init, false);
            assert_eq!(states.len(), 5);
            assert!(events.ends_with("= ffffffff\n"), "{events}");
        }
        // These source models expose each binding separately. Check the first event
        // on both engines and exercise the packed limits with the boundary fixtures.
        let prefix_only = matches!(name, "wide_fork" | "fork_violation" | "sum_count");
        let stop_modes: &[bool] = if prefix_only { &[true] } else { &[false, true] };
        if prefix_only {
            let (first, kept) = interp_walk(&it, TraceWalk::Builds, &m.meta.init, true);
            assert_eq!(first, "K 0 1 1\n= 1\n", "{name}");
            assert_eq!(kept, [vec![1]], "{name}");
            if name == "fork_violation" {
                let mut args = [Value::Array(vec![Value::int(Int::U64, 1)])];
                assert_eq!(
                    it.call("invariants_hold", &mut args, None).unwrap().bits(),
                    Some(1)
                );
            }
        }
        let w = m.meta.words as usize;
        // a short search over the walk's own kept successors, which stays small however many
        // copies a build counts
        let mut states: Vec<Vec<u64>> = m.meta.init.chunks(w).map(<[u64]>::to_vec).collect();
        let mut seen: HashSet<Vec<u64>> = states.iter().cloned().collect();
        let mut at = 0;
        while !prefix_only && at < states.len() && states.len() < 40 {
            let (_, kept) = interp_walk(&it, TraceWalk::Builds, &states[at], false);
            for t in kept {
                if states.len() < 40 && seen.insert(t.clone()) {
                    states.push(t);
                }
            }
            at += 1;
        }
        let mut want = String::new();
        for s in &states {
            for &stop in stop_modes {
                for walk in TraceWalk::ALL {
                    want += &interp_walk(&it, walk, s, stop).0;
                }
            }
        }
        events += want.lines().filter(|l| !l.starts_with('=')).count();
        pruned += want.lines().filter(|l| l.starts_with('P')).count();
        ordered += want.lines().filter(|l| l.starts_with('B')).count();

        let emitted = emit_rust_with(
            &m,
            &RustOptions {
                crate_attrs: false,
                emit_pruned_trace: false,
                ..RustOptions::default()
            },
        )
        .unwrap_or_else(|e| panic!("{name}: {e}"));
        assert!(
            emitted.features.sinks.contains(&SinkProtocol::Trace),
            "{name}"
        );
        let indented: String = emitted.code.lines().map(|l| format!("    {l}\n")).collect();
        let literal: Vec<String> = states
            .iter()
            .map(|s| {
                let ws: Vec<String> = s.iter().map(|w| format!("{w:#x}")).collect();
                format!("[{}]", ws.join(", "))
            })
            .collect();
        let src = format!(
            "#![allow(dead_code, unused_variables, unused_assignments, unreachable_code, unused_comparisons)]\n{}",
            driver
                .replace("@MODEL@", &indented)
                .replace("@STATES@", &literal.join(", "))
                .replace(
                    "@STOP_MODES@",
                    if prefix_only { "true" } else { "false, true" }
                )
        );
        let rs_path = dir.join(format!("{name}.rs"));
        std::fs::write(&rs_path, src).unwrap();
        let got = compile_and_run_bin(
            &rs_path,
            &dir.join(name),
            &["-C", "opt-level=1", "-C", "overflow-checks=on"],
        );
        assert_eq!(got, want, "{name}");
    }
    assert!(events >= 200, "only {events} events");
    assert!(pruned >= 4, "only {pruned} pruned events");
    assert!(ordered >= 100, "only {ordered} ordered builds");
    let _ = std::fs::remove_dir_all(&dir);
}

/// The model file `--out` writes and the rustc runner builds, compiled as the host includes
/// it: a search through its host entry points reaches TLC's counts, and its `trace` module
/// prints every reached state as the state layout every other backend decodes by prints it.
/// The models cover records, functions, sets of strings, wide sequences, sparse sets and
/// several variables of each
#[test]
fn runner_files_search_to_tlc_counts_and_print_states_as_the_layout_decodes() {
    let dir = scratch("runner");
    let driver = r#"#[path = "model.rs"]
mod model;

use std::collections::HashSet;

struct Collect {
    out: Vec<model::State>,
    generated: u64,
}

impl model::Sink for Collect {
    fn generated(&mut self) {
        self.generated += 1;
    }
    fn emit(&mut self, s: &model::State) {
        self.out.push(*s);
    }
    fn overflow(&mut self) {}
    fn pruned(&mut self, _code: u32) {}
}

fn main() {
    let p = model::Params;
    let mut seen = HashSet::new();
    let mut order: Vec<model::State> = Vec::new();
    for s in &model::INIT {
        if seen.insert(model::fingerprint(s)) {
            order.push(*s);
        }
    }
    let mut generated = model::INIT_GENERATED;
    let mut at = 0;
    while at < order.len() && order.len() < 100_000 {
        let s = order[at];
        at += 1;
        let mut k = Collect { out: Vec::new(), generated: 0 };
        let _ = model::successors(&s, &p, &mut k);
        generated += k.generated;
        for t in k.out {
            if seen.insert(model::fingerprint(&t)) {
                order.push(t);
            }
        }
    }
    println!("{} {generated}", order.len());
    for s in order.iter().take(20_000) {
        let words: Vec<String> = s.iter().map(|w| format!("{w:x}")).collect();
        let mut line = words.join(" ");
        for i in 0..model::VAR_NAMES.len() {
            line.push('\t');
            model::trace::fmt_var(s, i, &mut line).unwrap();
        }
        println!("{line}");
    }
}
"#;
    let names = [
        ("ewd998big_n2", Some("16354 83308")),
        ("trace_rich", None),
        ("trace_values", None),
        ("trace_samelevel", None),
        ("trace_missionaries", None),
        ("trace_wideseq", None),
        ("trace_familycut", None),
        ("trace_pruned", None),
        ("sym_sparse", None),
        ("voting", None),
    ];
    let failures: Vec<String> = std::thread::scope(|sc| {
        let runs: Vec<_> = names
            .iter()
            .map(|&(name, counts)| {
                let dir = dir.join(name);
                sc.spawn(move || -> Result<usize, String> {
                    let rm = rust_model(name);
                    let layout = rm.layout;
                    std::fs::create_dir_all(&dir).unwrap();
                    std::fs::write(dir.join("model.rs"), &rm.src).unwrap();
                    std::fs::write(dir.join("main.rs"), driver).unwrap();
                    let out = compile_and_run_bin(
                        &dir.join("main.rs"),
                        &dir.join(name),
                        &["-C", "opt-level=1", "-C", "overflow-checks=on"],
                    );
                    let mut lines = out.lines();
                    let first = lines.next().ok_or(format!("{name}: no output"))?;
                    if let Some(want) = counts
                        && first != want
                    {
                        return Err(format!("{name}: searched to {first}, TLC to {want}"));
                    }
                    let mut states = 0;
                    for line in lines {
                        let mut cols = line.split('\t');
                        let words: Vec<u64> = cols
                            .next()
                            .unwrap()
                            .split(' ')
                            .map(|w| u64::from_str_radix(w, 16).unwrap())
                            .collect();
                        for (i, got) in cols.enumerate() {
                            let want = layout
                                .decode_var(&words, i)
                                .ok_or(format!("{name}: no variable {i}"))?
                                .to_tla();
                            if got != want {
                                return Err(format!(
                                    "{name}: variable {i} of {words:x?} prints as {got}, the layout decodes {want}"
                                ));
                            }
                        }
                        states += 1;
                    }
                    Ok(states)
                })
            })
            .collect();
        runs.into_iter()
            .filter_map(|h| match h.join().unwrap() {
                Ok(n) if n > 0 => None,
                Ok(_) => Some("a model printed no state".into()),
                Err(e) => Some(e),
            })
            .collect()
    });
    assert!(failures.is_empty(), "{}", failures.join("\n"));
    let _ = std::fs::remove_dir_all(&dir);
}

/// A sink that skips pruned checks (`Sink::PRUNED` false) runs none of them, so a wide fork
/// whose representative the CONSTRAINT prunes still stops the run as an overflow, while a sink
/// that checks them gets the pruned state's failure in its place, as the interpreter does
#[test]
fn a_sink_without_pruned_checks_keeps_the_wide_fork_overflow() {
    let dir = scratch("wide_fork_unpruned");
    let m = wide_fork_boundary();
    assert!(
        m.meta.checks.pruned_codes().is_some(),
        "WideFork checks the state Small prunes"
    );
    let it = Interp::new(&m).expect("interp");
    let w = m.meta.words as usize;

    #[derive(Default)]
    struct Rec {
        generated: u64,
        emitted: Vec<Vec<u64>>,
        overflows: u32,
        pruned: Vec<u32>,
    }
    impl interp::Sink for Rec {
        fn generated(&mut self) {
            self.generated += 1;
        }
        fn overflow(&mut self) {
            self.overflows += 1;
        }
        fn emit(&mut self, v: Value) {
            let Value::Array(ws) = v else {
                panic!("a state")
            };
            self.emitted.push(
                ws.into_iter()
                    .map(|x| match x {
                        Value::Int(_, n) => u64::try_from(n).expect("a word"),
                        _ => panic!("a word"),
                    })
                    .collect(),
            );
        }
        fn pruned(&mut self, code: u32) {
            self.pruned.push(code);
        }
    }
    // the interpreter's search from Init, one line per state expanded
    let mut want = String::new();
    let mut states: Vec<Vec<u64>> = m.meta.init.chunks(w).map(<[u64]>::to_vec).collect();
    let mut at = 0;
    while at < states.len() {
        let s = Value::Array(
            states[at]
                .iter()
                .map(|&x| Value::Int(Int::U64, i128::from(x)))
                .collect(),
        );
        let mut rec = Rec::default();
        it.call("successors", &mut [s], Some(&mut rec)).unwrap();
        writeln!(
            want,
            "{:?}: {} {} {:?}",
            states[at], rec.generated, rec.overflows, rec.pruned
        )
        .unwrap();
        for t in rec.emitted {
            if !states.contains(&t) {
                states.push(t);
            }
        }
        at += 1;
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
struct Rec<const P: bool> {{ generated: u64, emitted: Vec<m::State>, overflows: u32, pruned: Vec<u32> }}
impl<const P: bool> m::Sink for Rec<P> {{
    const PRUNED: bool = P;
    fn generated(&mut self) {{ self.generated += 1; }}
    fn emit(&mut self, s: &m::State) {{ self.emitted.push(*s); }}
    fn overflow(&mut self) {{ self.overflows += 1; }}
    fn pruned(&mut self, code: u32) {{ self.pruned.push(code); }}
}}
fn search<const P: bool>() -> String {{
    let mut out = String::new();
    let mut states: Vec<m::State> = m::INIT.to_vec();
    let mut at = 0;
    while at < states.len() {{
        let mut rec = Rec::<P> {{ generated: 0, emitted: Vec::new(), overflows: 0, pruned: Vec::new() }};
        let _ = m::successors(&states[at], &mut rec);
        out += &format!("{{:?}}: {{}} {{}} {{:?}}\n", states[at].to_vec(), rec.generated, rec.overflows, rec.pruned);
        for t in rec.emitted {{
            if !states.contains(&t) {{
                states.push(t);
            }}
        }}
        at += 1;
    }}
    out
}}
fn main() {{
    print!("{{}}--\n{{}}", search::<true>(), search::<false>());
}}
"#,
        code = emitted.code
    );
    let rs_path = dir.join("wide_fork.rs");
    let exe_path = dir.join("wide_fork");
    std::fs::write(&rs_path, rs).unwrap();
    let stdout = compile_and_run_bin(&rs_path, &exe_path, &["-C", "overflow-checks=on"]);
    let (checked, skipped) = stdout.split_once("--\n").expect("both searches");
    assert_eq!(
        checked, want,
        "a sink that checks pruned states, as the interpreter"
    );
    // from x = 2 the wide fork's representative x = 3 fails Inv: reported as that pruned
    // failure in place of the overflow, or as the overflow by a sink that skips the check
    assert_eq!(checked, "[0]: 1 1 []\n[1]: 1 0 []\n[2]: 1 0 [1]\n");
    assert_eq!(skipped, "[0]: 1 1 []\n[1]: 1 0 []\n[2]: 1 1 []\n");
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn the_runner_decodes_states_only_by_the_layout_its_module_was_lowered_with() {
    // two runs of one spec whose constants name other model values, and two specs, each pair
    // as wide
    let runs = ["{a, b}", "{c, d}"].map(|p| {
        swapped_run(
            "---- MODULE Swap ----\nCONSTANT P\nVARIABLE x\nInit == x \\in P\nNext == \\E p \\in P : x' = p\n====\n",
            &format!("CONSTANT P = {p}\nINIT Init\nNEXT Next\n"),
        )
    });
    let specs = [
        rust_model("packed_invariant_fault"),
        rust_model("fork_fault"),
    ];
    let header: Vec<String> = Vec::new();
    let emit = |module: &VerifiedModule, layout| {
        emit_runner(
            module,
            &RunnerSource {
                header: &header,
                layout,
            },
        )
    };
    for [a, b] in [&runs, &specs] {
        assert_eq!(a.layout.words(), b.layout.words());
        assert_ne!(a.layout, b.layout);
        for (own, other) in [(a, b), (b, a)] {
            let emitted = emit(&own.module, &own.layout).expect("the module's own layout");
            // the file `--out` writes is the same code under its doc header
            assert!(own.src.ends_with(&emitted.code));
            assert!(emit(&own.module, &other.layout).is_err());
        }
    }
}

/// The generated model file of the module `tla` checked under `cfg`, with its verdict
/// module and state layout
fn swapped_run(tla: &str, cfg: &str) -> RustModel {
    let fixture = pipeline::Fixture::load("Swap", tla, cfg).unwrap();
    runner(
        "Swap",
        fixture
            .compile(fixtures::VERDICT, Default::default())
            .unwrap(),
    )
}

struct RustModel {
    module: VerifiedModule,
    layout: warpspec_trace::Layout,
    src: String,
}

fn rust_model(name: &str) -> RustModel {
    runner(name, fixtures::compile(name, fixtures::VERDICT))
}

fn runner(name: &str, package: warpspec_gen::pipeline::CompiledPackage) -> RustModel {
    let layout = package.layout().clone();
    let module = package.lir().expect("verdict artifact").clone();
    let src = emit_runner(
        &module,
        &RunnerSource {
            header: &[name.to_owned()],
            layout: &layout,
        },
    )
    .unwrap()
    .code;
    RustModel {
        module,
        layout,
        src,
    }
}

fn ordered_model(checks: &str) -> RustModel {
    swapped_run(
        r"---- MODULE Swap ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1
A == x = 0
B == x # 1
Fault == 1 \div (1 - x) = 1
Keep == x = 0
====",
        &format!("INIT Init\nNEXT Next\nINVARIANTS {checks}\n"),
    )
}

#[test]
fn runner_executes_ordered_and_indexed_checks() {
    let dir = scratch("ordered-checks");
    for (checks, codes) in [
        ("A B Fault", [1, 2, 3 | warpspec_abi::INV_EVAL_ERROR]),
        ("Fault A B", [1 | warpspec_abi::INV_EVAL_ERROR, 2, 3]),
    ] {
        let model = ordered_model(checks);
        std::fs::write(dir.join("model.rs"), model.src).unwrap();
        std::fs::write(
            dir.join("main.rs"),
            r#"mod model;
fn main() {
    let p = model::Params;
    assert_eq!(model::INIT_GENERATED,1);
    assert_eq!(model::INIT,[[0]]);
    let mut path = vec![(0,[0])];
    model::trace::successors(&[0], |slot,t| path.push((slot,*t)));
    assert_eq!(path,[(0,[0]),(0,[1])]);
    assert_eq!(model::invariants_hold(&[0],&p),0);
    let s = &path[1].1;
    let codes = [1,2,3].map(|k| model::invariant_failed(s,&p,k));
    assert_eq!(model::invariants_hold(s,&p),codes[0]);
    println!("{codes:?}");
}"#,
        )
        .unwrap();
        assert_eq!(
            compile_and_run_bin(&dir.join("main.rs"), &dir.join("ordered"), &[]),
            format!("{codes:?}\n")
        );
    }
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn runner_rejects_incomplete_models_before_execution() {
    let model = ordered_model("A B Fault");
    let original = model.module.into_module();
    let mut slots = original.clone();
    slots
        .consts
        .retain(|c| !matches!(c.name.as_str(), "FAULT_SITE_COUNT" | "SLOT_ACTION_IDS"));
    let slots = verify(slots).unwrap();
    assert!(slots.runner_shape().is_err());
    assert!(
        emit_runner(
            &slots,
            &RunnerSource {
                header: &[],
                layout: &model.layout
            }
        )
        .is_err()
    );
    assert!(!original.meta.sites.is_empty());
    for name in [
        "successors",
        "invariants_hold",
        "invariant_failed",
        "fingerprint",
        "fingerprint_hi",
        "fault",
        "cursor_done",
        "enabled",
        "build",
        "check_invariant_2",
    ] {
        let mut m = original.clone();
        m.funcs.retain(|f| f.name != name);
        assert!(verify(m).is_err(), "{name}");
    }
    let corruptions: &[fn(&mut Module)] = &[
        |m| m.meta.sites.clear(),
        |m| {
            m.meta.invariant_names.pop();
        },
        |m| m.meta.tlc_action_ids.clear(),
        |m| m.meta.tlc_action_ids[0] = 7,
        |m| m.meta.layout = None,
        |m| {
            m.funcs
                .iter_mut()
                .find(|f| f.name == "invariant_failed")
                .unwrap()
                .params[1]
                .pass = Pass::Ref
        },
        |m| {
            m.consts.iter_mut().find(|c| c.name == "FAM").unwrap().value =
                warpspec_lir::ir::ConstVal::Int(0)
        },
        |m| m.consts.retain(|c| c.name != "FAULT_SITE_COUNT"),
        |m| m.meta.init_generated = 0,
        |m| {
            let body = m.func("check_invariant_1").unwrap().body.clone();
            m.funcs
                .iter_mut()
                .find(|f| f.name == "invariants_hold")
                .unwrap()
                .body = body;
        },
        |m| {
            // swapping the k == 1 and k == 2 guards breaks indexed dispatch while keeping call order
            let failed = m
                .funcs
                .iter_mut()
                .find(|f| f.name == "invariant_failed")
                .unwrap();
            let [
                warpspec_lir::ir::Stmt::If { cond: c1, .. },
                warpspec_lir::ir::Stmt::If { cond: c2, .. },
                ..,
            ] = failed.body.stmts.as_mut_slice()
            else {
                panic!("expected if branches in invariant_failed");
            };
            std::mem::swap(c1, c2);
        },
        |m| {
            // SLOTS must be u64
            m.consts.iter_mut().find(|c| c.name == "SLOTS").unwrap().ty =
                warpspec_lir::ir::Ty::Int(warpspec_lir::ir::Int::U32);
        },
        |m| {
            // check_invariant_1 must take (&State) -> u32 without sink
            m.funcs
                .iter_mut()
                .find(|f| f.name == "check_invariant_1")
                .unwrap()
                .sink = true;
        },
    ];
    for (i, corrupt) in corruptions.iter().enumerate() {
        let mut m = original.clone();
        corrupt(&mut m);
        assert!(verify(m).is_err(), "corruption {i}");
    }
    let mut pruned = ordered_model("A B Fault\nCONSTRAINT Keep")
        .module
        .into_module();
    let mut pruned_err = pruned.clone();
    pruned_err.pruned_trace = Some(Err("omitted".into()));
    assert!(verify(pruned_err).is_err());
    let mut bad_flag = pruned.clone();
    let mut codes = pruned.meta.checks.pruned_codes().unwrap().clone();
    codes.truncated = 0;
    bad_flag.meta.checks = CheckCoverage::Complete(PrunedChecks::Lowered(codes));
    assert!(verify(bad_flag).is_err());
    let mut bad_init_pruned = pruned.clone();
    bad_init_pruned.meta.checks =
        CheckCoverage::Complete(PrunedChecks::Lowered(PrunedCodes::canonical(vec![99])));
    bad_init_pruned.meta.init_at = vec![0, 1];
    bad_init_pruned.meta.init_generated = 2;
    assert!(verify(bad_init_pruned).is_err());
    assert!(pruned.pruned_trace.take().is_some());
    assert!(verify(pruned).is_err());
    // runtime models with pruned checks omit pruned decoders so effects are not repeated
    let runtime_fixture = pipeline::Fixture::load(
        "Swap",
        r"---- MODULE Swap ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == (x' = 1) \/ (PrintT(99) /\ x' = 0)
I == x = 0
Keep == x = 0
====",
        "INIT Init\nNEXT Next\nCONSTRAINT Keep\nINVARIANT I\n",
    )
    .unwrap();
    let runtime_pruned = runner(
        "Swap",
        runtime_fixture
            .compile(
                warpspec_gen::pipeline::CompileRequest::verdict(
                    warpspec_gen::pipeline::CompileTarget::Cpu(
                        warpspec_gen::pipeline::EffectGrant::Runtime,
                    ),
                ),
                Default::default(),
            )
            .unwrap(),
    );
    assert!(runtime_pruned.module.meta.runtime);
    assert!(runtime_pruned.module.meta.checks.pruned_codes().is_some());
    assert!(matches!(runtime_pruned.module.pruned_trace, Some(Err(_))));
    let mut dropped = original;
    dropped.meta.checks =
        CheckCoverage::Incomplete(MissingChecks::Configured(PrunedChecks::NotNeeded));
    assert_eq!(
        verify(dropped.clone()).unwrap_err(),
        warpspec_lir::VerifyError::DroppedChecks
    );
    assert!(emit_rust(&verify_probe(dropped).unwrap()).is_err());
}

#[test]
fn runner_decodes_the_pruned_failure_at_its_cursor() {
    let model = ordered_model("A B Fault\nCONSTRAINT Keep");
    let dir = scratch("pruned-cursor");
    std::fs::write(dir.join("model.rs"), model.src).unwrap();
    std::fs::write(
        dir.join("main.rs"),
        r#"mod model;
fn main() {
    model::trace::pruned(&[0], |slot,code,cursor| {
        let mut x = String::new();
        model::trace::fmt_pruned_var(&[0],slot,cursor,0,&mut x).unwrap();
        println!("{slot} {code} {cursor:?} {x}");
    });
}"#,
    )
    .unwrap();
    assert_eq!(
        compile_and_run_bin(&dir.join("main.rs"), &dir.join("pruned"), &[]),
        "0 1 [0] 1\n"
    );
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn invalid_handles_reject_the_whole_rustc_trace_value() {
    use warpspec_lir::ir::{Intern, LayoutId, PrunedTrace};
    use warpspec_trace::Layout;
    use warpspec_trace::layout::{Lay, Map, Pos, Ty as Field, Var};

    // a bad sequence element must not shift the next record field
    let leaf = |off, width, ty| Lay::Leaf {
        at: Pos {
            word: 0,
            off,
            width,
        },
        ty,
    };
    let record = Lay::Map(Map::Rec(vec![
        (
            "a".into(),
            Lay::Map(Map::Seq(vec![
                leaf(32, 1, Field::Bool),
                leaf(0, 32, Field::Handle),
            ])),
        ),
        ("b".into(), leaf(33, 1, Field::Bool)),
    ]));
    let base = ordered_model("A B Fault\nCONSTRAINT Keep");
    let layout = Layout::new(
        1,
        vec![Var {
            name: "x".into(),
            lay: record,
        }],
        base.layout.slot_names().to_vec(),
        vec![],
    )
    .unwrap();
    let mut decoder = ModuleBuilder::new(CheckCoverage::UNPRUNED);
    let words = |n| Ty::Array(Box::new(Ty::Int(Int::U64)), n);
    decoder
        .func("pruned_var", Ty::Unit, false, |f| {
            let state = f.param("s", words(1), Pass::Ref)?;
            f.param("k", Ty::Int(Int::U32), Pass::Value)?;
            f.param(
                "it",
                words(base.module.runner_shape().unwrap().famw),
                Pass::Ref,
            )?;
            f.param("i", Ty::Int(Int::U64), Pass::Value)?;
            let mut b = f.body();
            b.host_stmt(HostFn::VisitOpen, vec![StagedVal::u32(1)])?;
            b.host_stmt(HostFn::VisitInt, vec![StagedVal::i64(7)])?;
            b.host_stmt(
                HostFn::VisitHandle,
                vec![state.get().index(StagedVal::u64(0))?.cast(Int::U32)?],
            )?;
            b.host_stmt(HostFn::VisitClose, vec![])?;
            b.ret_unit()
        })
        .unwrap();
    let mut m = base.module.into_module();
    m.intern = Some(Intern::default());
    m.meta.layout = Some(LayoutId::for_model(&layout, m.intern.as_ref()));
    m.pruned_trace = Some(Ok(PrunedTrace {
        funcs: decoder.finish().unwrap().funcs,
        strings: vec![],
        init: vec![],
    }));
    let src = emit_runner(
        &verify(m).unwrap(),
        &RunnerSource {
            header: &[],
            layout: &layout,
        },
    )
    .unwrap();
    let dir = scratch("invalid-handles");
    std::fs::write(dir.join("model.rs"), src.code).unwrap();
    std::fs::write(
        dir.join("main.rs"),
        r#"mod model;
use model::trace::{self, DecodeError, Text};
use warpspec_intern::{Handle, Unanswered};

fn main() {
    let arena = model::gm::arena();
    let good = [u64::from(arena.boolean(true))];
    let mut out = String::new();
    trace::fmt_var(&good, 0, &mut out).unwrap();
    assert_eq!(out, "[a |-> <<FALSE, TRUE>>, b |-> FALSE]");
    out.clear();
    trace::fmt_pruned_var(&good, 0, &[], 0, &mut out).unwrap();
    assert_eq!(out, "<<7, TRUE>>");
    out.clear();
    for id in [u32::MAX, u32::MAX - 1] {
        let bad = [u64::from(id)];
        let err = Err(DecodeError::InvalidHandle(id));
        let mut v = Text::new(&mut out);
        assert_eq!(trace::try_var(&bad, 0, &mut v), err);
        assert_eq!(trace::var(&bad, 0, &mut v), err);
        assert_eq!(trace::pruned_var(&bad, 0, &[], 0, &mut v), err);
        assert!(trace::fmt_var(&bad, 0, &mut out).is_err());
        assert!(trace::fmt_pruned_var(&bad, 0, &[], 0, &mut out).is_err());
        assert_eq!(out, "");
    }
    assert_eq!(arena.unanswered(), Some(&Unanswered::InvalidHandle(Handle::FAILED)));
    println!("ok");
}"#,
    )
    .unwrap();
    assert_eq!(run_with_intern(&dir), "ok\n");
    std::fs::remove_dir_all(dir).unwrap();
}

fn run_with_intern(dir: &Path) -> String {
    let value = dir.join("libwarpspec_value.rlib");
    let intern = dir.join("libwarpspec_intern.rlib");
    compile_lib(
        &root().join("crates/value/src/lib.rs"),
        &value,
        &["--crate-name=warpspec_value"],
    )
    .unwrap();
    compile_lib(
        &root().join("crates/intern/src/lib.rs"),
        &intern,
        &[
            "--crate-name=warpspec_intern",
            "--extern",
            &format!("warpspec_value={}", value.display()),
        ],
    )
    .unwrap();
    let args = ["-L", dir.to_str().unwrap(), "--extern", "warpspec_intern"];
    compile_and_run_bin(&dir.join("main.rs"), &dir.join("check"), &args)
}

#[test]
fn varying_domain_runner_fails_inv_on_the_first_successor() {
    let dir = scratch("varying-domain");
    let model = rust_model("varying_domain");
    std::fs::write(dir.join("model.rs"), model.src).unwrap();
    std::fs::write(
        dir.join("main.rs"),
        r#"mod model;
use model::{Params, Sink, State};

#[derive(Default)]
struct Next { generated: u64, states: Vec<State> }
impl Sink for Next {
    fn generated(&mut self) { self.generated += 1; }
    fn emit(&mut self, s: &State) { self.states.push(*s); }
    fn overflow(&mut self) { panic!() }
    fn pruned(&mut self, _: u32) { panic!() }
}
fn main() {
    let mut next = Next::default();
    assert_eq!(model::INVARIANT_NAMES, ["Inv"]);
    assert_eq!(model::INIT_GENERATED, 1);
    let [initial] = model::INIT;
    assert_eq!(model::invariants_hold(&initial, &Params), 0);
    model::successors(&initial, &Params, &mut next);
    assert_eq!(next.generated, 1);
    let [successor] = next.states.as_slice() else { panic!() };
    assert_eq!(model::invariants_hold(successor, &Params), model::INV_EVAL_ERROR | 1);
    for state in [&initial, successor] {
        let mut v = String::new();
        model::trace::fmt_var(state, 0, &mut v).unwrap();
        println!("v = {v}");
    }
    assert_eq!(model::gm::unanswered(), None);
}"#,
    )
    .unwrap();
    assert_eq!(run_with_intern(&dir), "v = 0\nv = 1\n");
}
