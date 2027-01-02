//! CLI verdicts and state counts from one-worker TLC on wide integer intervals.
#[path = "support/harness.rs"]
mod harness;
#[path = "support/pipeline.rs"]
mod pipeline;

use serde_json::Value;
use std::{path::Path, process::Command};

const BACKENDS: &[&str] = &["auto", "interp", "jit", "rustc"];
const CFG: &str = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
const FORALL_WIDE: &str = r"\A i \in 1..60000 : IF i = 1 THEN x' = 0 ELSE x' # i";
const HIDDEN_FAULT: &str =
    r"\A i \in 1..70000 : IF i = 1 THEN x' = 0 ELSE IF i = 70000 THEN FALSE ELSE 1 \div 0 = x'";
const REACHED_FAULT: &str =
    r"\A i \in 1..60000 : IF i = 1 THEN x' = 0 ELSE IF i = 2 THEN FALSE ELSE 1 \div 0 = x'";

fn module(name: &str, action: &str) -> String {
    format!(
        "---- MODULE {name} ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == {action}\n====\n"
    )
}

fn run(spec: &Path, backend: &str) -> Command {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_warpspec"));
    cmd.arg("check").arg(spec).args([
        "--cpu",
        "--cpu-backend",
        backend,
        "--threads",
        "1",
        "--json",
    ]);
    cmd
}

fn check(action: &str, backends: &[&str], exit: i32, generated: u64) {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("ForallWide.tla");
    std::fs::write(&spec, module("ForallWide", action)).unwrap();
    std::fs::write(spec.with_extension("cfg"), CFG).unwrap();
    for backend in crate::harness::active_backends(backends) {
        let out = run(&spec, backend).output().unwrap();
        assert_eq!(out.status.code(), Some(exit), "{backend} {action}: {out:?}");
        let report: Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(report["exit_code"], exit);
        if backend != "auto" {
            assert_eq!(report["cpu_backend"], backend);
        }
        let stats = if exit == 0 {
            assert_eq!(report["result"], "ok");
            &report["stats"]
        } else {
            assert_eq!(report["error"]["kind"], "next_evaluation");
            assert_eq!(report["trace"].as_array().unwrap().len(), 1);
            assert_eq!(report["trace"][0]["vars"]["x"], 0);
            if report["cpu_backend"] == "interp" {
                &report["stopped_bfs"]
            } else {
                &report["compiled_bfs"]
            }
        };
        assert_eq!(
            stats["generated"], generated,
            "{backend} {action}: {report}"
        );
        assert_eq!(stats["distinct"], 1);
        assert_eq!(stats["depth"], 1);
    }
}

#[test]
fn wide_guards_reach_the_last_member() {
    for (guard, generated) in [
        (r"\A i \in 1..60000 : i > 0", 2),
        (r"\A i \in 1..90000 : i < 90000", 1),
        (r"\E i \in 1..60000 : i = 60000", 2),
    ] {
        check(&format!(r"x' = 0 /\ ({guard})"), BACKENDS, 0, generated);
    }
}

#[test]
fn nested_existential_assigns_on_the_last_member() {
    // A top-level existential is split into separate actions at startup.
    check(
        r"x = 0 /\ (\E i \in 1..60000 : i = 60000 /\ x' = 0)",
        BACKENDS,
        0,
        2,
    );
}

#[test]
fn wide_universal_assignments() {
    for (action, generated) in [
        (FORALL_WIDE, 2),
        (r"\A i \in 1..60000 : x' = i", 1),
        (
            r"\A i \in 1..60000 : IF i = 1 THEN (x' = 0 \/ x' = 0) ELSE x' = 0",
            3,
        ),
        (
            r"(\A i \in 1..60000 : IF i = 1 /\ x = 0 THEN x' = 0 ELSE i # 0) /\ x' = 0",
            2,
        ),
    ] {
        check(action, BACKENDS, 0, generated);
    }
}

#[test]
fn universal_action_visits_the_first_member_then_the_tail_in_reverse() {
    for (action, exit) in [
        (HIDDEN_FAULT, 0),
        (REACHED_FAULT, 255),
        (
            r"\A i \in 1..60000 : IF i = 1 THEN x' = 0 ELSE IF i >= 59999 THEN TRUE ELSE IF i = 59998 THEN FALSE ELSE 1 \div 0 = x'",
            0,
        ),
        (
            r"\A i \in 1..60000 : IF i = 1 THEN FALSE ELSE 1 \div 0 = x",
            0,
        ),
        (
            r"\A i \in 1..60000 : IF i = 1 THEN x' = 1 \div 0 ELSE FALSE",
            255,
        ),
        (
            r"\A i \in 2147423648..2147483647 : IF i = 2147423648 THEN x' = 0 ELSE IF i = 2147483647 THEN FALSE ELSE 1 \div 0 = x'",
            0,
        ),
    ] {
        check(action, BACKENDS, exit, 1);
    }
}

#[test]
fn a_new_assignment_in_the_tail_can_fall_back() {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("TailAssigns.tla");
    let action = r"\A i \in 1..60000 : IF i = 60000 THEN x' = 0 ELSE i # 0";
    std::fs::write(&spec, module("TailAssigns", action)).unwrap();
    std::fs::write(spec.with_extension("cfg"), CFG).unwrap();
    for backend in crate::harness::active_backends(&["jit", "rustc", "auto"]) {
        let out = run(&spec, backend)
            .env("WARPSPEC_TIER0_MAX_STATES", "0")
            .output()
            .unwrap();
        let report: Value = serde_json::from_slice(&out.stdout).unwrap();
        if backend == "auto" {
            assert_eq!(out.status.code(), Some(0), "{report}");
            assert_eq!(report["cpu_backend"], "interp", "{report}");
            assert_eq!(report["stats"]["generated"], 2, "{report}");
            assert_eq!(report["stats"]["distinct"], 1, "{report}");
            assert_eq!(report["stats"]["depth"], 1, "{report}");
        } else {
            assert_eq!(out.status.code(), Some(1), "{report}");
            assert_eq!(report["error"]["kind"], "runner", "{report}");
            assert_eq!(report["error"]["reason"], "unsupported", "{report}");
            assert!(report["stats"].is_null(), "{report}");
        }
    }
}

#[test]
fn wide_universal_actions_in_the_lir_interpreter() {
    use warpspec_abi::FaultCause;
    use warpspec_gen::pipeline::{CompileRequest, CompileTarget, EffectGrant};
    use warpspec_lir::interp::{Error, Interp, Sink, Value};
    use warpspec_lir::ir::Int;
    use warpspec_lir::traced::{Event, Outcome, TraceWalk};

    #[derive(Default)]
    struct Builds(Vec<(u32, Outcome, Vec<u64>)>);

    impl Sink for Builds {
        fn generated(&mut self) {
            unreachable!("an ordered walk reports builds")
        }
        fn overflow(&mut self) {
            unreachable!("an ordered walk reports builds")
        }
        fn emit(&mut self, _: Value) {
            unreachable!("an ordered walk reports builds")
        }
        fn pruned(&mut self, _: u32) {
            unreachable!("an ordered walk reports builds")
        }

        fn trace(&mut self, event: Event<'_>) -> Result<bool, Error> {
            let Event::Build {
                copies,
                outcome,
                state,
                ..
            } = event
            else {
                panic!("unexpected event: {event:?}");
            };
            self.0.push((copies, outcome, state.to_vec()));
            Ok(false)
        }
    }

    for action in [FORALL_WIDE, HIDDEN_FAULT, REACHED_FAULT] {
        let request = CompileRequest::verdict(CompileTarget::Cpu(EffectGrant::Denied));
        let package = pipeline::Fixture::load("ForallWide", &module("ForallWide", action), CFG)
            .unwrap()
            .compile(request, Default::default())
            .unwrap();
        let lir = package.lir().unwrap();
        assert_eq!(lir.meta.init_generated, 1);
        let init = lir
            .meta
            .init
            .iter()
            .map(|&w| Value::int(Int::U64, i128::from(w)));
        let mut builds = Builds::default();
        Interp::new(lir)
            .unwrap()
            .call(
                TraceWalk::Ordered.name(),
                &mut [Value::Array(init.collect())],
                Some(&mut builds),
            )
            .unwrap();
        match action {
            FORALL_WIDE => assert_eq!(builds.0, [(1, Outcome::Kept, lir.meta.init.clone())]),
            HIDDEN_FAULT => assert!(builds.0.is_empty(), "{:?}", builds.0),
            _ => {
                let [(_, Outcome::Failed { fault, .. }, _)] = builds.0.as_slice() else {
                    panic!("expected one failed build: {:?}", builds.0);
                };
                assert_eq!(FaultCause::from_code(*fault), Some(FaultCause::ModuleError));
            }
        }
    }
}

#[test]
fn wide_existential_choice_and_set_operations() {
    for action in [
        r"\E i \in 1..60000 : i = 60000 /\ x' = 0",
        r"x' = (CHOOSE i \in 1..60000 : i >= 59999) - 59999",
        r"x' = 0 /\ {i \in 1..60000 : i > 59999} = {60000}",
        r"x' = 0 /\ {i % 2 : i \in 1..60000} = {0,1}",
        r"x' = 0 /\ UNION {{i % 2} : i \in 1..60000} = {0,1}",
    ] {
        check(action, &["auto", "interp"], 0, 2);
    }
}
