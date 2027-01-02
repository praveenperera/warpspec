//! TLC finishes Init or the current parent before honoring a stop request

use crate::evaluation_order::{Decline, assert_declined};
use crate::gen_error_class::{Answer, forced};
use crate::harness::{AUTO_COLD, counts};
use crate::support::{check, modes, tlc, write_spec};
use std::fs;

const CFG: &str =
    "INIT Init NEXT Next INVARIANT Inv CONSTRAINT C ACTION_CONSTRAINT A CHECK_DEADLOCK FALSE";

#[test]
fn stop_between_dequeues() {
    for (pre, init, next, inv, constraint, action, totals) in [
        (
            "Stop == StopNow\nASSUME Stop",
            "TRUE",
            "TRUE",
            "TRUE",
            "TRUE",
            "TRUE",
            (8, 5, 0, 3),
        ),
        (
            "ASSUME StopNow",
            "TRUE",
            "TRUE",
            "TRUE",
            "TRUE",
            "TRUE",
            (2, 2, 2, 1),
        ),
        ("", "StopNow", "TRUE", "TRUE", "TRUE", "TRUE", (2, 2, 2, 1)),
        ("", "TRUE", "StopNow", "TRUE", "TRUE", "TRUE", (4, 3, 2, 2)),
        (
            "",
            "TRUE",
            "TRUE",
            "x > 0 \\/ StopNow",
            "TRUE",
            "TRUE",
            (2, 2, 2, 1),
        ),
        (
            "",
            "TRUE",
            "TRUE",
            "x < 2 \\/ StopNow",
            "TRUE",
            "TRUE",
            (4, 3, 2, 2),
        ),
        (
            "",
            "TRUE",
            "TRUE",
            "TRUE",
            "x < 2 \\/ StopNow",
            "TRUE",
            (4, 3, 2, 2),
        ),
        (
            "",
            "TRUE",
            "TRUE",
            "TRUE",
            "TRUE",
            "x' < 2 \\/ StopNow",
            (4, 3, 2, 2),
        ),
        (
            "ASSUME TLCSet(\"exit\", FALSE) /\\ TLCSet(\"exit\", 1)",
            "TRUE",
            "TRUE",
            "TRUE",
            "TRUE",
            "TRUE",
            (8, 5, 0, 3),
        ),
    ] {
        let dir = tempfile::tempdir().unwrap();
        let spec = format!(
            r#"---- MODULE Main ----
EXTENDS Naturals, TLC
VARIABLE x
{pre}
Init == x \in {{0,1}} /\ {init}
Next == x < 3 /\ x' \in {{x+1,x+2}} /\ {next}
Inv == PrintT(x) /\ ({inv})
C == {constraint}
A == {action}
====
"#
        )
        .replace("StopNow", r#"TLCSet("exit", TRUE)"#);
        let (tla, cfg) = write_spec(dir.path(), "Main", &spec, CFG);
        let (generated, distinct, queue, depth) = totals;
        if queue > 0 {
            for backend in crate::harness::active_backends(&["jit", "rustc"]) {
                let (code, v) = check(&tla, &cfg, backend, &[]);
                assert_eq!(code, Some(1), "{backend} {spec} {v}");
                assert_eq!(v["result"], "stopped");
                assert!(v["stats"].is_null());
            }
        }
        for backend in [AUTO_COLD, "interp"] {
            for extra in [vec![], vec!["--continue".into()]] {
                let (code, v) = check(&tla, &cfg, backend, &extra);
                assert_eq!(code, Some(0), "{spec} {v}");
                assert_eq!(counts(&v), (distinct, generated, depth), "{spec} {v}");
                assert_eq!(v["stats"]["queue"], queue);
                assert_eq!(
                    v["prints"],
                    serde_json::json!((0..distinct).map(|x| x.to_string()).collect::<Vec<_>>())
                );
                assert!(v["trace"].is_null());
            }
        }
        let (code, text) = tlc(dir.path(), "interp", &["Main"]);
        assert_eq!(code, Some(0), "{text}");
        assert!(text.contains(&format!("{generated} states generated, {distinct} distinct states found, {queue} states left on queue.")),"{text}");
    }
}

#[test]
fn ordered_files() {
    for backend in crate::harness::active_backends(&[AUTO_COLD, "interp", "jit", "rustc"]) {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().display();
        let spec = format!(
            r#"---- MODULE Main ----
EXTENDS Naturals, TLC, Json, CSV, CBOR
VARIABLE x
Log(i) == CSVWrite("%s", <<i>>, "{path}/order.csv") /\ JsonSerialize("{path}/out.json", <<i>>) /\ CBORSerialize("{path}/out.cbor", <<i>>) /\ CSVWriteRecord([v |-> i], ",", FALSE, "{path}/records.csv")
Init == x \in {{0,1}} /\ Log(x)
Next == x < 2 /\ ((x' = x+1 /\ Log(x'+10)) \/ (x' = x+2 /\ Log(x'+20)))
Inv == Log(x+30)
====
"#
        );
        let (tla, cfg) = write_spec(
            dir.path(),
            "Main",
            &spec,
            "INIT Init NEXT Next INVARIANT Inv CHECK_DEADLOCK FALSE",
        );
        for extra in modes(dir.path(), backend).into_iter().rev() {
            for name in ["order.csv", "records.csv", "out.json", "out.cbor"] {
                let _ = fs::remove_file(dir.path().join(name));
            }
            let (code, v) = check(&tla, &cfg, backend, &extra);
            if backend == AUTO_COLD || (backend == "interp" && extra.is_empty()) {
                assert_eq!(code, Some(0), "{v}");
                assert_eq!(counts(&v), (4, 6, 2));
                assert_eq!(v["stats"]["queue"], 0);
                assert!(v["trace"].is_null());
                for name in ["order.csv", "records.csv"] {
                    assert_eq!(
                        fs::read(dir.path().join(name)).unwrap(),
                        b"0\n30\n1\n31\n11\n22\n32\n12\n23\n33\n"
                    );
                }
                assert_eq!(fs::read(dir.path().join("out.json")).unwrap(), b"[33]");
                assert_eq!(
                    fs::read(dir.path().join("out.cbor")).unwrap(),
                    [0x81, 0x18, 0x21]
                );
            } else {
                assert_eq!(code, Some(1), "{backend} {extra:?} {v}");
                assert_eq!(v["result"], "stopped");
                for name in ["order.csv", "records.csv", "out.json", "out.cbor"] {
                    assert!(!dir.path().join(name).exists());
                }
            }
        }
    }
}

#[test]
fn finish_the_parent_and_report_deadlock() {
    for (next, code, totals) in [
        (
            r#"(x' = 2 /\ TLCSet("exit", TRUE)) \/ x' = 3"#,
            0,
            (4, 4, 3, 2),
        ),
        (
            r#"x = 0 /\ TLCSet("exit", TRUE) /\ x' = 1 /\ FALSE"#,
            11,
            (2, 2, 1, 1),
        ),
    ] {
        let dir = tempfile::tempdir().unwrap();
        let spec = format!(
            r#"---- MODULE Main ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x \in {{0,1}}
Next == {next}
====
"#
        );
        write_spec(dir.path(), "Main", &spec, "INIT Init NEXT Next");
        let (generated, distinct, queue, depth) = totals;
        for backend in [AUTO_COLD, "interp"] {
            for args in [&["Main"][..], &["-continue", "Main"]] {
                let (exit, text) = tlc(dir.path(), backend, args);
                assert_eq!(exit, Some(code), "{text}");
                assert!(text.contains(&format!("{generated} states generated, {distinct} distinct states found, {queue} states left on queue.")),"{text}");
                assert!(
                    text.contains(&format!(
                        "The depth of the complete state graph search is {depth}."
                    )),
                    "{text}"
                );
                if code == 11 {
                    assert!(
                        text.contains("Deadlock reached") && text.contains("x = 0"),
                        "{text}"
                    );
                } else {
                    assert!(!text.contains("State 1:"));
                }
            }
        }
    }
}

#[test]
fn trace_recovery_never_commits_a_partial_file() {
    for backend in crate::harness::active_backends(&[AUTO_COLD, "interp", "jit", "rustc"]) {
        for extra in [vec![], vec!["--continue".into()]] {
            let dir = tempfile::tempdir().unwrap();
            let file = dir.path().join("log.csv");
            fs::write(&file, "before\n").unwrap();
            let spec = format!(
                r#"---- MODULE Main ----
EXTENDS Naturals, TLC, CSV
VARIABLE x
Init == x = 0 /\ CSVWrite("i%s", <<x>>, "{0}")
Next == x < 3 /\ x' = x + 1 /\ CSVWrite("n%s", <<x'>>, "{0}")
Inv == x # 2
====
"#,
                file.display()
            );
            let (tla, cfg) = write_spec(
                dir.path(),
                "Main",
                &spec,
                "INIT Init NEXT Next INVARIANT Inv",
            );
            let (code, v) = check(&tla, &cfg, backend, &extra);
            assert_eq!(code, Some(1), "{v}");
            assert_eq!(v["result"], "stopped");
            assert_eq!(fs::read(&file).unwrap(), b"before\n");
        }
    }
}

#[test]
fn incomplete_liveness_graph_is_refused() {
    let dir = tempfile::tempdir().unwrap();
    let (tla, cfg) = write_spec(
        dir.path(),
        "Main",
        r#"---- MODULE Main ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == (x < 3 /\ x' = x + 1 /\ (x = 0 => TLCSet("exit", TRUE))) \/ (x = 3 /\ x' = 0)
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Prop == <>(x = 3)
====
"#,
        "SPECIFICATION Spec PROPERTY Prop",
    );
    for backend in crate::harness::active_backends(&[AUTO_COLD, "interp", "jit", "rustc"]) {
        let (code, v) = check(&tla, &cfg, backend, &[]);
        if forced(backend) {
            assert_declined(
                backend,
                code,
                &v,
                Decline::Runner("unsupported construct in compiled model"),
            );
            continue;
        }
        assert_eq!(code, Some(1), "{v}");
        assert_eq!(v["result"], "stopped");
        assert!(
            v["error"]["message"].as_str().unwrap().contains("TLCSet"),
            "{v}"
        );
    }
}

#[test]
fn view_and_constraints_keep_duplicate_successor_order() {
    let dir = tempfile::tempdir().unwrap();
    let file = dir.path().join("log.csv");
    let spec = format!(
        r#"---- MODULE Main ----
EXTENDS Naturals, TLC, CSV
VARIABLE x, y
L(t, v) == CSVWrite("%s%s", <<t, v>>, "{}")
Init == x \in {{0,1}} /\ y = 0 /\ L("i", x)
Next == \/ x < 3 /\ x' \in {{x+1, x+2}} /\ y' = y /\ L("n", x')
        \/ x < 3 /\ x' = x /\ y' = 1 - y /\ L("s", x')
Inv == L("v", x)
C == L("c", x) /\ x < 4
A == L("a", x') /\ TRUE
View == x
====
"#,
        file.display()
    );
    let (tla, cfg) = write_spec(dir.path(), "Main", &spec, &format!("{CFG} VIEW View"));
    let expected = "i0 c0 v0 i1 c1 v1 n1 c1 a1 n2 c2 a2 v2 s0 c0 a0 n2 c2 a2 n3 c3 a3 v3 s1 c1 a1 n3 c3 a3 n4 c4 v4 s2 c2 a2"
        .split_whitespace().map(|s|format!("\"{}\"{}\n",&s[..1],&s[1..])).collect::<String>();
    for backend in [AUTO_COLD, "interp"] {
        let (code, v) = check(&tla, &cfg, backend, &[]);
        assert_eq!(code, Some(0), "{v}");
        assert_eq!(counts(&v), (4, 11, 2));
        assert_eq!(fs::read_to_string(&file).unwrap(), expected);
        fs::remove_file(&file).unwrap();
    }
}

#[test]
fn cached_settings_do_not_change_the_checker() {
    let dir = tempfile::tempdir().unwrap();
    let (tla, cfg) = write_spec(
        dir.path(),
        "Main",
        r#"---- MODULE Main ----
EXTENDS Naturals, TLC
VARIABLE x
Stop == TLCSet("exit", TRUE)
SetKey == TLCSet("s:k", 1)
ASSUME Stop /\ TLCSet("s:k", 2) /\ SetKey /\ TLCGet("s:k") = 2
Init == x \in {0,1}
Next == x < 3 /\ x' \in {x+1,x+2}
Inv == x < 5
====
"#,
        "INIT Init NEXT Next INVARIANT Inv CHECK_DEADLOCK FALSE",
    );
    for backend in crate::harness::active_backends(&[AUTO_COLD, "interp", "jit", "rustc"]) {
        let (code, v) = check(&tla, &cfg, backend, &[]);
        assert_eq!(code, Some(0), "{v}");
        assert_eq!(counts(&v), (5, 8, 3));
        assert_eq!(v["stats"]["queue"], 0);
    }
}

#[test]
fn an_invariant_reads_the_pending_replacement() {
    let dir = tempfile::tempdir().unwrap();
    let file = dir.path().join("state.json");
    fs::write(&file, "[9]").unwrap();
    let spec = format!(
        r#"---- MODULE Main ----
EXTENDS Naturals, Json
VARIABLE x
Init == x = 0 /\ JsonSerialize("{0}", <<x>>)
Next == x' = x
Inv == JsonDeserialize("{0}") = <<x>>
====
"#,
        file.display()
    );
    let (tla, cfg) = write_spec(
        dir.path(),
        "Main",
        &spec,
        "INIT Init NEXT Next INVARIANT Inv",
    );
    for backend in crate::harness::active_backends(&[AUTO_COLD, "interp", "jit", "rustc"]) {
        let (code, v) = check(&tla, &cfg, backend, &[]);
        if matches!(backend, AUTO_COLD | "interp") {
            assert_eq!(code, Some(0), "{v}");
            assert_eq!(counts(&v), (1, 2, 1));
            assert!(v["trace"].is_null());
            assert_eq!(fs::read(&file).unwrap(), b"[0]");
            fs::write(&file, "[9]").unwrap();
        } else {
            assert_eq!(code, Some(1), "{v}");
            assert_eq!(v["result"], "stopped");
            assert_eq!(fs::read(&file).unwrap(), b"[9]");
        }
    }
}

#[test]
fn check_destinations_before_the_first_write() {
    for backend in crate::harness::active_backends(&[AUTO_COLD, "interp", "jit", "rustc"]) {
        for create in [false, true] {
            let dir = tempfile::tempdir().unwrap();
            let path = dir.path().display();
            let file = dir.path().join("ok.csv");
            fs::write(&file, "before\n").unwrap();
            let first = if create {
                format!(r#"JsonSerialize("{path}/new/out.json", <<x>>)"#)
            } else {
                format!(r#"CSVWrite("%s", <<x>>, "{path}/ok.csv")"#)
            };
            let spec = format!(
                r#"---- MODULE Main ----
EXTENDS Naturals, TLC, CSV, Json
VARIABLE x
Init == x = 0 /\ {first}
Next == x = 0 /\ x' = 1 /\ CSVWrite("%s", <<x'>>, "{path}/new/x.csv")
====
"#
            );
            let (tla, cfg) = write_spec(
                dir.path(),
                "Main",
                &spec,
                "INIT Init NEXT Next CHECK_DEADLOCK FALSE",
            );
            let (code, v) = check(&tla, &cfg, backend, &[]);
            assert_eq!(fs::read(&file).unwrap(), b"before\n");
            if create && [AUTO_COLD, "interp"].contains(&backend) {
                assert_eq!(code, Some(0), "{v}");
                assert_eq!(counts(&v), (2, 2, 2));
                assert_eq!(fs::read(dir.path().join("new/out.json")).unwrap(), b"[0]");
                assert_eq!(fs::read(dir.path().join("new/x.csv")).unwrap(), b"1\n");
            } else {
                assert_eq!(code, Some(1), "{v}");
                assert_eq!(v["result"], "stopped");
                assert!(!dir.path().join("new").exists());
            }
        }
    }
}

#[test]
fn next_retries_numeric_settings_and_keeps_named_settings() {
    for named in [false, true] {
        let dir = tempfile::tempdir().unwrap();
        let (definitions, guard) = if named {
            (
                "SetKey == TLCSet(\"s:k\", 1)\nASSUME TLCSet(\"s:k\", 2)",
                r#"SetKey /\ TLCGet("s:k") = 2 /\ "#,
            )
        } else {
            ("", "")
        };
        let spec = format!(
            r#"---- MODULE Main ----
EXTENDS Naturals, TLC
VARIABLE x
N == TLCSet(1, 5)
{definitions}
Init == x = 0
Next == x < 2 /\ x' = x + 1 /\ {guard}TLCSet(1, 0) /\ N /\ TLCGet(1) = 5
====
"#
        );
        let (tla, cfg) = write_spec(
            dir.path(),
            "Main",
            &spec,
            "INIT Init NEXT Next CHECK_DEADLOCK FALSE",
        );
        for backend in crate::harness::active_backends(&[AUTO_COLD, "interp", "jit", "rustc"]) {
            let (code, v) = check(&tla, &cfg, backend, &[]);
            let at = format!("named {named} on {backend}");
            if forced(backend) {
                // the compiled search fixes no order for a register's reads
                let why = if named {
                    Decline::Runner("unsupported construct in compiled model")
                } else {
                    Decline::Effects
                };
                assert_declined(&at, code, &v, why);
            } else {
                Answer::new(0, (3, 3, 3)).assert(&at, code, &v);
                assert_eq!(v["stats"]["queue"], 0);
            }
        }
    }
}

mod compiled_slots {
    use std::ops::ControlFlow;
    use std::process::Command;

    use warpspec_abi::{BuildOutcome, FAULT_ASSERT, pack_build};
    use warpspec_cranelift::{CompiledModel, CompiledProbe, Hosts, StateBuf, TracedModel};
    use warpspec_host::rt::{self, ExpansionReads, HOOKS};
    use warpspec_lir::build::{ModuleBuilder, StagedVal as V};
    use warpspec_lir::cpu::RuntimeHooks;
    use warpspec_lir::interp::{Error, Interp, Sink, Value};
    use warpspec_lir::ir::{HostFn, Int, Pass, Ty};
    use warpspec_lir::traced::{Event, Outcome, TraceWalk};
    use warpspec_lir::{GpuModule, RustOptions, VerifiedModule, emit_rust_with, verify};

    fn hooks() -> RuntimeHooks {
        RuntimeHooks {
            level: HOOKS.level,
            reg_has: HOOKS.reg_has,
            reg_get: HOOKS.reg_get,
            reg_set: HOOKS.reg_set,
            pr_begin: HOOKS.pr_begin,
            pr_text: HOOKS.pr_text,
            pr_int: HOOKS.pr_int,
            pr_next: HOOKS.pr_next,
            pr_end: HOOKS.pr_end,
            expand_begin: HOOKS.expand_begin,
            draw: rt::draw,
        }
    }

    // the mask deliberately omits both actions: a runtime walk must still visit them in order
    fn fixture() -> VerifiedModule {
        let mut m = ModuleBuilder::new();
        m.set_init(1, vec![0], 1);
        m.meta_mut().runtime = true;
        m.meta_mut().prints = true;
        m.meta_mut().one_worker = true;
        m.meta_mut().tlc_action_ids = vec![0, 1];
        m.add_abi_model_consts().unwrap();
        m.add_u64_const("SLOTS", 2).unwrap();
        let state = Ty::Array(Box::new(Ty::Int(Int::U64)), 1);
        let code = Ty::Int(Int::U32);
        let word = Ty::Int(Int::U64);
        m.func("rt_start", word.clone(), false, |f| {
            f.body().ret(V::host(
                HostFn::RegSet,
                vec![V::bool(true), V::u64(0), V::i64(1), V::i64(4)],
            )?)
        })
        .unwrap();
        m.func("fingerprint", word.clone(), false, |f| {
            let s = f.param("s", state.clone(), Pass::Ref)?;
            f.body().ret(s.get().index(V::u64(0))?)
        })
        .unwrap();
        m.func("invariants_hold", code.clone(), false, |f| {
            f.param("s", state.clone(), Pass::Ref)?;
            let v = V::host(HostFn::RegGet, vec![V::u64(0), V::i64(1)])?;
            f.body().ret(v.ne(V::i64(7))?.cast(Int::U32)?)
        })
        .unwrap();
        m.func("enabled", state.clone(), false, |f| {
            f.param("s", state.clone(), Pass::Ref)?;
            f.body().ret(V::fill(V::u64(0), 1))
        })
        .unwrap();
        m.func("advance", word, false, |f| {
            let mut b = f.body();
            let old = b.let_val("old", V::host(HostFn::RegGet, vec![V::u64(1), V::i64(1)])?)?;
            let draw = b.let_val("index", V::host(HostFn::Draw, vec![V::u64(2), V::u32(10)])?)?;
            b.if_then(draw.get().eq(V::u32(u32::MAX))?, |b| {
                b.ret(V::u64(u64::MAX))
            })?;
            let next = old
                .get()
                .wrapping_add(draw.get().cast(Int::I64)?)?
                .wrapping_add(V::host(HostFn::Level, vec![])?)?;
            let next = b.let_val("next", next)?;
            b.host_stmt(
                HostFn::RegSet,
                vec![V::bool(true), V::u64(3), V::i64(1), next.get()],
            )?;
            let t = V::host(HostFn::PrBegin, vec![V::bool(true), V::u64(4)])?;
            let t = V::host(HostFn::PrInt, vec![t, V::bool(true), old.get()])?;
            let t = V::host(HostFn::PrNext, vec![t, V::bool(true)])?;
            let t = V::host(HostFn::PrInt, vec![t, V::bool(true), next.get()])?;
            b.host_stmt(HostFn::PrEnd, vec![t, V::bool(true)])?;
            b.ret(next.get().cast(Int::U64)?)
        })
        .unwrap();
        m.func("successors", code.clone(), true, |f| {
            f.param("s", state.clone(), Pass::Ref)?;
            let mut b = f.body();
            b.host_stmt(HostFn::ExpandBegin, vec![])?;
            let next = b.let_val("next", b.call("advance", vec![])?)?;
            b.sink_generated()?;
            b.sink_emit(V::fill(next.get(), 1))?;
            b.sink_overflow()?;
            b.ret(V::u32(1))
        })
        .unwrap();
        for name in ["build", "fault"] {
            m.func(name, code.clone(), false, |f| {
                f.param("s", state.clone(), Pass::Ref)?;
                let t = f.param("t", state.clone(), Pass::RefMut)?;
                let k = f.param("k", code.clone(), Pass::Value)?;
                let mut b = f.body();
                if name == "fault" {
                    return b.ret(V::u32(FAULT_ASSERT));
                }
                b.if_then(k.get().eq(V::u32(0))?, |b| {
                    b.assign(t.place(), V::fill(b.call("advance", vec![])?, 1))?;
                    b.ret(V::u32(pack_build(BuildOutcome::Built, 1)))
                })?;
                b.assign(t.place(), V::fill(V::u64(19), 1))?;
                b.ret(V::u32(pack_build(BuildOutcome::Overflow, 1)))
            })
            .unwrap();
        }
        verify(m.finish().unwrap()).unwrap()
    }

    #[derive(Default)]
    struct Rows {
        generated: u32,
        emitted: Vec<Value>,
        overflows: u32,
        builds: Vec<(u32, Outcome, u64)>,
    }

    impl Sink for Rows {
        fn generated(&mut self) {
            self.generated += 1;
        }
        fn emit(&mut self, s: Value) {
            self.emitted.push(s);
        }
        fn overflow(&mut self) {
            self.overflows += 1;
        }
        fn pruned(&mut self, _: u32) {
            panic!("no pruned states")
        }
        fn trace(&mut self, event: Event<'_>) -> Result<bool, Error> {
            let Event::Build {
                slot,
                outcome,
                state,
                ..
            } = event
            else {
                panic!("ordered build")
            };
            self.builds.push((slot, outcome, state[0]));
            Ok(false)
        }
    }

    #[test]
    fn saved_inputs_drive_recounts_and_fault_walks() {
        let m = fixture();
        assert!(GpuModule::try_from(m.clone()).is_err());
        assert!(CompiledProbe::compile(&m.clone().into()).is_err());
        let mut invalid = m.clone().into_module();
        invalid.meta.one_worker = false;
        assert!(verify(invalid).is_err());
        let hosts = Hosts::new(&m, Some(hooks().into()));
        let jit = CompiledModel::compile_in(&m, &hosts).unwrap();
        let trace = TracedModel::compile_with(&m, &hosts).unwrap();
        let interp = Interp::new(&m).unwrap().with_runtime(hooks());
        let zero = || Value::Array(vec![Value::int(Int::U64, 0)]);
        let expected = [
            (0, Outcome::Kept, 7),
            (
                1,
                Outcome::Failed {
                    fault: FAULT_ASSERT,
                    site: 19,
                },
                19,
            ),
        ];
        for native in [false, true] {
            rt::begin();
            rt::set_level(1);
            let mut draws = [2, 9].into_iter();
            rt::set_draw_source(move |_| draws.next().unwrap_or(u32::MAX));
            interp.call("rt_start", &mut [], None).unwrap();
            assert_eq!(jit.invariants_hold(&[0]), 1);
            let before = rt::effects();
            let search = || {
                if native {
                    let mut out = StateBuf::new(1);
                    assert_eq!(jit.successors(&[0], &mut out), 1);
                    assert_eq!(out.states().collect::<Vec<_>>(), [&[7]]);
                    assert_eq!(out.overflow_at(), Some(1));
                } else {
                    let mut rows = Rows::default();
                    let count = interp
                        .call("successors", &mut [zero()], Some(&mut rows))
                        .unwrap();
                    assert_eq!(count, Value::int(Int::U32, 1));
                    assert_eq!((rows.generated, rows.overflows), (1, 1));
                    assert_eq!(rows.emitted, [Value::Array(vec![Value::int(Int::U64, 7)])]);
                }
            };
            search();
            assert_eq!(rt::effects() - before, 3);
            assert_eq!(jit.invariants_hold(&[7]), 0);
            assert_eq!(
                interp.call("invariants_hold", &mut [zero()], None).unwrap(),
                Value::int(Int::U32, 0)
            );
            let saved = ExpansionReads::current();
            rt::expand_begin();
            rt::set_level(6);
            rt::reg_set(true, 0, 1, 99);
            let after = rt::effects();
            saved.replay(search).unwrap();
            let mut rows = Rows::default();
            saved
                .replay(|| interp.call(TraceWalk::Ordered.name(), &mut [zero()], Some(&mut rows)))
                .unwrap()
                .unwrap();
            assert_eq!(rows.builds, expected);
            let mut builds = Vec::new();
            saved
                .replay(|| {
                    trace.walk(TraceWalk::Ordered, &[0], &mut |event| {
                        let Event::Build {
                            slot,
                            outcome,
                            state,
                            ..
                        } = event
                        else {
                            panic!("ordered build")
                        };
                        builds.push((slot, outcome, state[0]));
                        ControlFlow::Continue(())
                    })
                })
                .unwrap();
            assert_eq!(builds, expected);
            assert_eq!(saved.replay(|| rt::draw(2, 11)), None);
            assert_eq!(rt::effects(), after);
            assert_eq!(
                (rt::reg_get(0, 1), rt::level(), rt::draw(2, 10)),
                (99, 6, 9)
            );
        }
    }

    #[test]
    fn emitted_calls_run_in_slot_order() {
        let emitted = emit_rust_with(&fixture(), &RustOptions::default()).unwrap();
        assert!(emitted.features.host_fns.contains(&HostFn::Draw));
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("slots.rs");
        let exe = dir.path().join("slots");
        std::fs::write(&path, emitted.code + r#"
mod rt {
    pub fn expand_begin() -> u64 { println!("begin"); 0 }
    pub fn reg_get(fx: u64, i: i64) -> i64 { println!("read {fx} {i}"); 4 }
    pub fn draw(fx: u64, bound: u32) -> u32 { println!("draw {fx} {bound}"); 2 }
    pub fn level() -> i64 { println!("level"); 1 }
    pub fn reg_set(on: bool, fx: u64, i: i64, v: i64) -> u64 { assert!(on); println!("set {fx} {i} {v}"); 0 }
    pub fn pr_begin(on: bool, fx: u64) -> u64 { assert!(on); fx }
    pub fn pr_int(t: u64, on: bool, v: i64) -> u64 { assert!(on); print!("{v}"); t }
    pub fn pr_next(t: u64, on: bool) -> u64 { assert!(on); print!("  "); t }
    pub fn pr_end(t: u64, on: bool) -> u64 { assert!(on); println!(); t }
}
struct Rows;
impl Sink for Rows {
    fn generated(&mut self) { println!("generated"); }
    fn emit(&mut self, s: &State) { println!("kept {}", s[0]); }
    fn overflow(&mut self) { println!("fault"); }
    fn pruned(&mut self, _: u32) { panic!() }
}
fn main() {
    rt_start();
    assert_eq!(successors(&[0], &mut Rows), 1);
}
"#).unwrap();
        let output = Command::new("rustc")
            .args(["--edition=2024", "-Dwarnings"])
            .arg(path)
            .arg("-o")
            .arg(&exe)
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        let run = Command::new(exe).output().unwrap();
        assert!(run.status.success());
        assert_eq!(
            String::from_utf8(run.stdout).unwrap(),
            "set 0 1 4\nbegin\nread 1 1\ndraw 2 10\nlevel\nset 3 1 7\n4  7\ngenerated\nkept 7\nfault\n"
        );
    }
}

/// Specs whose search prints or reads the registers Init set, but writes none. TLC 2026.11.28
/// with one worker answers each alike: Inv fails on x = 2 (exit 12) with 3 states generated,
/// 3 distinct, depth 3, and the trace x = 0, 1, 2; a spec that prints prints "init", 3 and 4
/// as it searches, and again each time it rebuilds the trace
const PRINTS: &str = r#"---- MODULE PrintSteps ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0 /\ PrintT("init")
Next == x < 3 /\ PrintT(x + 3) /\ x' = x + 1
Inv == x < 2
====
"#;

const PRINT_READS: &str = r#"---- MODULE PrintReads ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0 /\ TLCSet(1, 3) /\ PrintT("init")
Next == x < 3 /\ PrintT(x + TLCGet(1)) /\ x' = x + 1
Inv == x < 2
====
"#;

const READS: &str = r#"---- MODULE ReadOnly ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0 /\ TLCSet(1, 3)
Next == x < 3 /\ x' = x + TLCGet(1) - 2
Inv == x < 2
====
"#;

/// The verdict module's runtime metadata for `tla`: whether it calls the runtime, runs on one
/// worker and prints
fn runtime_flags(dir: &std::path::Path, name: &str, tla: &str, cfg: &str) -> (bool, bool, bool) {
    use warpspec_gen::pipeline::{
        self, CompileOptions, CompileRequest, CompileTarget, CompiledArtifact, EffectGrant,
    };
    use warpspec_interp::{Limits, Options, RunConfig, StartupOutcome, startup};

    let (spec, config) = write_spec(dir, name, tla, cfg);
    let snapshot = startup(
        &spec,
        &config,
        RunConfig::recorded(Options::default(), Limits::default()),
        |outcome| {
            let StartupOutcome::Ready(ready) = outcome else {
                panic!("expected startup snapshot")
            };
            Ok(ready.snapshot().unwrap().clone())
        },
    )
    .unwrap();
    let compile = |target| {
        let input = snapshot
            .compiler_input(CompileRequest::verdict(target))
            .unwrap();
        pipeline::compile(&input, CompileOptions::default())
    };
    for target in [CompileTarget::Cpu(EffectGrant::Denied), CompileTarget::Gpu] {
        assert!(compile(target).is_err(), "{name}");
    }
    let package = compile(CompileTarget::Cpu(EffectGrant::Runtime)).unwrap();
    let CompiledArtifact::Verdict(m) = package.artifact() else {
        panic!("expected a verdict module")
    };
    (m.meta.runtime, m.meta.one_worker, m.meta.prints)
}

/// A search that prints, or whose only writes are Init's, is not declared as one that writes
/// registers: only a search write serializes the workers. Only a search print is declared as
/// one, as the host reads Init's from what the model's start records
#[test]
fn prints_and_init_writes_leave_the_search_parallel() {
    let dir = tempfile::tempdir().unwrap();
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    for (name, tla, cfg, flags) in [
        (
            "PrintOnly",
            r#"---- MODULE PrintOnly ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = Print(Print("left", 2), Print("right", 0))
Next == \/ PrintT(4) /\ x' = 1 /\ x' = 2
        \/ PrintT(5) /\ x' = 2
        \/ PrintT(6) /\ UNCHANGED x
Keep == x < 2
====
"#,
            "INIT Init\nNEXT Next\nCONSTRAINT Keep\n",
            (true, false, true),
        ),
        ("PrintSteps", PRINTS, cfg, (true, false, true)),
        (
            "InitWrites",
            r#"---- MODULE InitWrites ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0 /\ TLCSet(1, 3) /\ PrintT("init")
Next == x < 3 /\ x' = x + 1
====
"#,
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
            (true, false, false),
        ),
        (
            "SearchWrites",
            r#"---- MODULE SearchWrites ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x < 3 /\ TLCSet(1, x) /\ x' = x + 1
====
"#,
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
            (true, true, false),
        ),
    ] {
        assert_eq!(runtime_flags(dir.path(), name, tla, cfg), flags, "{name}");
    }
}

/// Every CPU backend gives TLC's verdict, counts, trace and prints for a search that prints or
/// reads registers without writing one, or stops with no part of an answer
#[test]
fn prints_and_reads_answer_as_tlc_or_stop() {
    let dir = tempfile::tempdir().unwrap();
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let xs = |v: &serde_json::Value| -> Vec<serde_json::Value> {
        v["trace"]
            .as_array()
            .unwrap_or_else(|| panic!("a trace: {v}"))
            .iter()
            .map(|s| s["vars"]["x"].clone())
            .collect()
    };
    let printed: Vec<&str> = ["\"init\"", "3", "4"].repeat(3);
    for (name, tla, prints) in [
        ("PrintSteps", PRINTS, printed.clone()),
        ("PrintReads", PRINT_READS, printed),
        ("ReadOnly", READS, vec![]),
    ] {
        let (tla, cfg) = write_spec(dir.path(), name, tla, cfg);
        for backend in crate::harness::active_backends(&[AUTO_COLD, "interp", "jit", "rustc"]) {
            let (code, v) = check(&tla, &cfg, backend, &["--threads".into(), "1".into()]);
            if matches!(backend, AUTO_COLD | "interp") {
                assert_eq!(code, Some(12), "{name} {backend}: {v}");
                assert_eq!(v["result"], "violation", "{name} {backend}: {v}");
                assert_eq!(counts(&v), (3, 3, 3), "{name} {backend}: {v}");
                assert_eq!(xs(&v), [0, 1, 2], "{name} {backend}: {v}");
                assert_eq!(
                    v["prints"],
                    serde_json::json!(prints),
                    "{name} {backend}: {v}"
                );
            } else {
                // the compiled backends do not run these effects yet
                assert_eq!(code, Some(1), "{name} {backend}: {v}");
                assert_eq!(v["result"], "stopped", "{name} {backend}: {v}");
                assert!(
                    v["stats"].is_null() && v["trace"].is_null(),
                    "{name} {backend}: {v}"
                );
                assert_eq!(v["prints"], serde_json::json!([]), "{name} {backend}: {v}");
            }
        }
    }
}
