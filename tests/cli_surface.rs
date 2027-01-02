//! Exercise CLI parsing, preflight refusals and backend selection
#[path = "support/harness.rs"]
mod harness;
use harness::SelectCpu;
use serde_json::{Value, json};
use std::{fs, process::Command};
use tempfile::TempDir;

fn model() -> TempDir {
    let dir = tempfile::tempdir().unwrap();
    fs::write(
        dir.path().join("Ring.tla"),
        "---- MODULE Ring ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 3\nInv == x < 2\n====\n",
    )
    .unwrap();
    fs::write(dir.path().join("Ring.cfg"), "INIT Init\nNEXT Next\n").unwrap();
    dir
}

fn check(dir: &TempDir) -> Command {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_warpspec"));
    cmd.current_dir(dir.path())
        .args(["check", "Ring.tla", "--json"])
        .env_remove("WARPSPEC_CPU_BACKEND")
        .env_remove("WARPSPEC_CACHE_DIR")
        .env_remove("WARPSPEC_CACHE_MAX")
        .env_remove("WARPSPEC_CODE_CACHE_MAX")
        .env_remove("WARPSPEC_LIVE_SPILL_RAM")
        .env_remove("WARPSPEC_CUDA_BACKEND");
    cmd
}

fn check_text(dir: &TempDir) -> Command {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_warpspec"));
    cmd.current_dir(dir.path())
        .args(["check", "Ring.tla"])
        .env_remove("WARPSPEC_CPU_BACKEND")
        .env_remove("WARPSPEC_CACHE_DIR")
        .env_remove("WARPSPEC_CACHE_MAX")
        .env_remove("WARPSPEC_CODE_CACHE_MAX")
        .env_remove("WARPSPEC_LIVE_SPILL_RAM")
        .env_remove("WARPSPEC_CUDA_BACKEND");
    cmd
}

fn tlc(dir: &TempDir) -> Command {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_warpspec"));
    cmd.current_dir(dir.path())
        .args(["tlc", "-workers", "1", "Ring"])
        .env_remove("WARPSPEC_CPU_BACKEND")
        .env_remove("WARPSPEC_CACHE_DIR");
    cmd
}

/// A cold automatic check races tier 0 against the JIT, so either may answer it. A named
/// engine must answer itself
fn assert_answered_by(report: &Value, engine: &str) {
    let actual = report["cpu_backend"].as_str().unwrap_or_default();
    let valid = match engine {
        "auto" => matches!(actual, "interp" | "jit"),
        named => actual == named,
    };
    assert!(valid, "{engine}: {report}");
}

fn run(cmd: &mut Command, code: i32) -> Value {
    let out = cmd.output().unwrap();
    assert_eq!(out.status.code(), Some(code), "{cmd:?}: {out:?}");
    let r: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(r["exit_code"], code);
    r
}

#[test]
fn backend_selection() {
    let dir = model();
    // default automatic selection without --cpu or --cpu-backend
    let default_run = run(check(&dir).env("WARPSPEC_NO_GPU", "1"), 0);
    assert_eq!(default_run["gpu_ineligible"]["outcome"], "cpu_fallback");
    assert_eq!(default_run["result"], "ok");
    assert_answered_by(&default_run, "auto");
    assert_eq!(default_run["stats"]["generated"], 4);
    assert_eq!(default_run["stats"]["distinct"], 3);

    for (requested, actual) in crate::harness::active_rows(
        [
            ("auto", "auto"),
            ("jit", "jit"),
            ("cranelift", "jit"),
            ("rustc", "rustc"),
            ("interp", "interp"),
        ],
        |row| row.0,
    ) {
        let r = run(check(&dir).arg("--cpu").cpu_backend_arg(requested), 0);
        assert_eq!(r["result"], "ok");
        assert_answered_by(&r, actual);
        assert_eq!(r["stats"]["generated"], 4);
        assert_eq!(r["stats"]["distinct"], 3);
    }
}

#[test]
fn continued_search_reports_shortest_traces() {
    let dir = model();
    fs::write(
        dir.path().join("Ring.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    )
    .unwrap();
    for backend in crate::harness::active_backends(&["auto", "interp", "jit", "rustc"]) {
        let r = run(check(&dir).arg("--continue").cpu_backend_arg(backend), 12);
        assert_eq!(r["stats"]["generated"], 4);
        assert_eq!(r["violations"][0]["name"], "Inv");
        assert_eq!(r["violations"][0]["depth"], 3);
        assert_eq!(r["trace"][2]["vars"]["x"], 2);
    }
}

/// A failure whose trace is longer than `--trace-limit` keeps its place and counts, and the
/// report says why it shows no trace
#[test]
fn a_continued_failure_says_why_its_trace_is_left_out() {
    let dir = model();
    fs::write(
        dir.path().join("Ring.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    )
    .unwrap();
    for backend in crate::harness::active_backends(&["auto", "interp", "jit", "rustc"]) {
        let args = ["--continue", "--trace-limit", "1", "--cpu-backend", backend];
        let r = run(check(&dir).args(args), 12);
        assert_eq!(r["stats"]["generated"], 4, "{r}");
        assert_eq!(r["violations"][0]["name"], "Inv", "{r}");
        assert_eq!(r["violations"][0]["depth"], 3, "{r}");
        assert!(r["violations"][0]["trace"].is_null(), "{r}");
        assert_eq!(
            r["violations"][0]["trace_error"],
            "trace exceeds --trace-limit"
        );
    }
}

#[test]
fn continued_next_error_reuses_the_admitted_trace() {
    let dir = model();
    fs::write(
        dir.path().join("Ring.tla"),
        r#"---- MODULE Ring ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 \div (1 - x)
Inv == x # 1
====
"#,
    )
    .unwrap();
    fs::write(
        dir.path().join("Ring.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    )
    .unwrap();
    for backend in crate::harness::active_backends(&["auto", "interp", "jit", "rustc"]) {
        for (flags, code) in [(&[][..], 11), (&["--no-deadlock"], 255)] {
            let r = run(
                check(&dir)
                    .arg("--continue")
                    .cpu_backend_arg(backend)
                    .args(flags),
                code,
            );
            assert_eq!(r["invariants_before_stop"], json!(["Inv"]));
            assert_eq!(harness::continued_stop(&r)["generated"], 2);
            assert_eq!(harness::continued_stop(&r)["distinct"], 2);
            assert_eq!(harness::continued_stop(&r)["queue"], 0);
            assert_eq!(r["trace"][1]["vars"]["x"], 1);
            let error = if code == 11 {
                "error_before_stop"
            } else {
                "error"
            };
            assert_eq!(r[error]["kind"], "next_evaluation");
        }
    }
}

#[test]
fn tlc_continues_in_occurrence_order_and_exits_zero() {
    let dir = model();
    fs::write(
        dir.path().join("Ring.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    )
    .unwrap();
    for backend in crate::harness::active_backends(&["auto", "interp", "jit", "rustc"]) {
        let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .current_dir(dir.path())
            .args(["tlc", "-workers", "1", "-continue", "-tool", "Ring.tla"])
            .cpu_backend_env(backend)
            .output()
            .unwrap();
        let text = String::from_utf8(out.stdout).unwrap();
        assert_eq!(out.status.code(), Some(0), "{text}");
        assert_eq!(text.matches("@!@!@STARTMSG 2110:1").count(), 1, "{text}");
        assert!(
            text.contains("4 states generated, 3 distinct states found"),
            "{text}"
        );
    }
}

#[test]
fn unsupported_requests_stop_without_search_results() {
    let dir = model();
    for flags in [
        &["--build-only", "--cpu", "--simulate"][..],
        &["--build-only", "--cpu-backend", "interp"],
    ] {
        let r = run(check(&dir).args(flags), 1);
        assert_eq!(r["result"], "stopped", "{flags:?}");
        assert_eq!(r["error"]["reason"], "unsupported", "{flags:?}: {r}");
        assert_eq!(r["prints"], json!([]));
        for key in ["stats", "trace", "violation", "cpu_backend", "simulation"] {
            assert_eq!(r.get(key), Some(&Value::Null), "{flags:?}: {r}");
        }
    }
    assert_eq!(files(&dir), ["Ring.cfg", "Ring.tla"]);
}

/// `--trace-limit` hides a counterexample with more states than it and keeps the rest of the
/// answer, on every engine and without `--continue`
#[test]
fn a_trace_past_its_limit_keeps_the_answer() {
    let dir = graph_model("Three");
    for backend in ["interp", "jit"] {
        let at = |limit: &str| {
            let args = ["--cpu-backend", backend, "--trace-limit", limit];
            run(check(&dir).args(args), 12)
        };
        let whole = at("1000");
        let states = whole["trace"].as_array().expect("a trace").len();
        assert_eq!(states, 3, "{whole}");
        assert_eq!(at("3")["trace"], whole["trace"], "{backend}");
        let short = at("2");
        assert!(short["trace"].is_null(), "{short}");
        assert_eq!(short["violation"], whole["violation"], "{short}");
        assert_eq!(short["stopped_bfs"], whole["stopped_bfs"], "{short}");
        assert!(
            short["notes"].as_array().unwrap().contains(&json!(
                "no counterexample trace: trace exceeds --trace-limit"
            )),
            "{short}"
        );
    }
}

/// The names in the model's directory, in order
fn files(dir: &TempDir) -> Vec<String> {
    let mut names: Vec<_> = fs::read_dir(dir.path())
        .unwrap()
        .map(|e| e.unwrap().file_name().into_string().unwrap())
        .collect();
    names.sort();
    names
}

/// A model whose search meets a pruned successor, a repeated one and two calls of an action
fn graph_model(invariant: &str) -> TempDir {
    let dir = model();
    fs::write(
        dir.path().join("Ring.tla"),
        "---- MODULE Ring ----
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\\ y \\in {0, 1}
Add(k) == x < 3 /\\ x' = x + k /\\ y' = y
Swap == y' = 1 - y /\\ x' = x
Never == FALSE /\\ UNCHANGED <<x, y>>
Next == (\\E k \\in {1, 2} : Add(k)) \\/ Swap \\/ Never
Small == x < 4
Two == x # 2
Three == x # 3
Stuck == x < 9
====
",
    )
    .unwrap();
    fs::write(
        dir.path().join("Ring.cfg"),
        format!("INIT Init\\nNEXT Next\\nCONSTRAINT Small\\nINVARIANT {invariant}\\n")
            .replace("\\n", "\n"),
    )
    .unwrap();
    dir
}

/// Every engine gives the same files and counts, since one writer labels each step
#[test]
fn dumps_and_coverage_agree_byte_for_byte_on_every_cpu_engine() {
    for (invariant, code, rows, graph) in [
        (
            "Stuck",
            0,
            json!([
                ["Init", 2, 2],
                ["Add", 6, 12],
                ["Swap", 0, 8],
                ["Never", 0, 0]
            ]),
            (8, 18),
        ),
        // the first state that fails ends the graph and the totals. TLC then counts Init and the
        // steps to it again, twice
        (
            "Two",
            12,
            json!([
                ["Init", 4, 4],
                ["Add", 2, 6],
                ["Swap", 0, 0],
                ["Never", 0, 0]
            ]),
            (4, 2),
        ),
    ] {
        let dir = graph_model(invariant);
        let mut first: Option<Vec<Vec<u8>>> = None;
        for cpu in crate::harness::active_backends(&["interp", "auto", "jit", "rustc"]) {
            let mut written = vec![];
            for (flag, key) in [("--dump-dot", "dump_dot"), ("--dump-states", "dump_states")] {
                let r = run(
                    check(&dir)
                        .args(["--coverage", flag, "out"])
                        .cpu_backend_arg(cpu),
                    code,
                );
                let expected = if cpu == "auto" { "jit" } else { cpu };
                assert_eq!(r["cpu_backend"], expected, "{r}");
                let row = |a: &Value| json!([a["action"], a["distinct"], a["generated"]]);
                let got: Vec<_> = r["coverage"].as_array().unwrap().iter().map(row).collect();
                assert_eq!(json!(got), rows, "{cpu} {invariant}");
                assert_eq!(
                    r["coverage"][1]["location"],
                    "line 5, col 1 to line 5, col 6 of module Ring"
                );
                let pruned = r["coverage_constraint_pruned"].as_u64().unwrap();
                assert_eq!(pruned, if code == 0 { 2 } else { 0 }, "{cpu}: {r}");
                let totals = harness::closing(&r);
                let totals = json!([totals["distinct"], totals["generated"]]);
                let counted = if code == 0 { [8, 22] } else { [4, 4] };
                assert_eq!(totals, json!(counted), "{cpu}: {r}");
                let holds = if key == "dump_dot" {
                    json!({"path":"out","nodes":graph.0,"edges":graph.1})
                } else {
                    json!({"path":"out","states":graph.0})
                };
                assert_eq!(r[key], holds, "{cpu}: {r}");
                written.push(fs::read(dir.path().join("out")).unwrap());
            }
            let first = first.get_or_insert_with(|| written.clone());
            assert!(*first == written, "{cpu} {invariant} wrote other bytes");
        }
        let files = first.unwrap().into_iter().map(String::from_utf8);
        let [dot, states] = files
            .map(Result::unwrap)
            .collect::<Vec<_>>()
            .try_into()
            .unwrap();
        assert!(dot.contains("[label=\"Add(1)\",color=\"black\",fontcolor=\"black\"];"));
        assert!(states.starts_with("State 1:\n/\\ x = 0\n/\\ y = 0\n\nState 2:\n"));
        assert!(states.contains(&format!("\nState {}:\n", graph.0)));
        assert!(!states.contains(&format!("\nState {}:\n", graph.0 + 1)));
    }
}

/// A dump shows a set TLC prints by its definition so wherever the interpreter may run, which
/// for `SUBSET S` is a large one. A set that is none of those leaves the check on the JIT
#[test]
fn a_dump_keeps_the_notation_of_a_described_set() {
    for (set, backend, shown, listed) in [
        ("0..x", "interp", "s = 0..1", "s = {0, 1}"),
        ("SUBSET {x}", "interp", "s = {{}, {1}}", "s = {{}, {1}}"),
        (
            "SUBSET (0..11)",
            "interp",
            "s = SUBSET (0..11)",
            "s = {{}, {0}, {1}, {2}",
        ),
        ("{x, x + 2}", "jit", "s = {1, 3}", "s = {1, 3}"),
    ] {
        let dir = model();
        let module = format!(
            "---- MODULE Ring ----\nEXTENDS Naturals\nVARIABLES x, s\nInit == x = 0 /\\ s = {{}}\n\
             Next == x < 3 /\\ x' = x + 1 /\\ s' = {set}\n====\n"
        );
        fs::write(dir.path().join("Ring.tla"), module).unwrap();
        for flag in ["--dump-states", "--dump-dot"] {
            let written = |cpu: &str, ran: &str| {
                let args = ["--no-deadlock", "--cpu-backend", cpu, flag, "out"];
                let r = run(check(&dir).args(args), 0);
                assert_eq!(r["cpu_backend"], ran, "{set} {cpu}: {r}");
                assert_eq!(r["stats"]["distinct"], 4, "{set} {cpu}: {r}");
                fs::read_to_string(dir.path().join("out")).unwrap()
            };
            let interp = written("interp", "interp");
            assert!(interp.contains(shown), "{set}: {interp}");
            assert_eq!(written("auto", backend), interp, "{set}");
            let jit = written("jit", "jit");
            assert!(jit.contains(listed), "{set}: {jit}");
        }
        // coverage writes no state, so no notation is lost
        let r = run(
            check(&dir).args(["--no-deadlock", "--cpu", "--coverage"]),
            0,
        );
        assert_eq!(r["cpu_backend"], "jit", "{set}: {r}");
    }
}

/// A row past the one a check ends at is never built where the model keeps an arena: the
/// successors of `{0, 1, 2}` here include one the JIT declines, and TLC stops before them
#[test]
fn a_row_past_the_violation_costs_an_arena_model_no_answer() {
    let dir = model();
    fs::write(
        dir.path().join("Ring.tla"),
        "---- MODULE Ring ----
EXTENDS Integers, FiniteSets
VARIABLE f
Init == f \\in {[i \\in 0..n |-> 0] : n \\in 0..3}
Same == f' = [k \\in DOMAIN f \\cup {4} |-> 0]
Mixed == Cardinality(DOMAIN f) >= 3 /\\ f' = [k \\in DOMAIN f \\cup {\"a\"} |-> 0]
Next == Same \\/ Mixed
Inv == DOMAIN f # {0, 1, 4}
====
",
    )
    .unwrap();
    fs::write(
        dir.path().join("Ring.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    )
    .unwrap();
    for threads in ["1", "4"] {
        for graph in [&["--coverage"][..], &["--dump-dot", "out"]] {
            let args = ["--cpu-backend", "jit", "--threads", threads];
            let r = run(check(&dir).args(args).args(graph), 12);
            assert_eq!(r["violation"]["property"], "Inv", "{threads}: {r}");
            let totals = harness::closing(&r);
            assert_eq!(totals["generated"], 6, "{threads}: {r}");
            assert_eq!(totals["distinct"], 6, "{threads}: {r}");
        }
    }
}

/// The compiled engines hold their graph through every storage policy that keeps one
#[test]
fn coverage_keeps_the_requested_storage() {
    let dir = graph_model("Stuck");
    let plain = run(check(&dir).args(["--cpu", "--coverage"]), 0);
    for flags in [
        &["--spill", "spill", "--spill-ram", "0"][..],
        &["--fp128"],
        &["--no-dense-bitmap"],
        &["--frontier", "64"],
        &["--threads", "2"],
    ] {
        let r = run(
            check(&dir)
                .args(["--cpu-backend", "jit", "--coverage"])
                .args(flags),
            0,
        );
        assert_eq!(r["coverage"], plain["coverage"], "{flags:?}");
    }
    // only a compiled search spills, so automatic selection keeps one
    let r = run(
        check(&dir).args(["--cpu", "--coverage", "--spill", "spill"]),
        0,
    );
    assert_eq!(r["cpu_backend"], "jit");
    assert_eq!(r["coverage"], plain["coverage"]);
}

#[test]
fn graph_options_exclude_the_gpu_before_the_probe() {
    let dir = model();
    for flags in [
        &["--dump-dot", "x"][..],
        &["--dump-states", "x"],
        &["--coverage"],
    ] {
        let r = run(check(&dir).args(flags).arg("--gpu"), 1);
        assert_eq!(r["gpu_ineligible"]["outcome"], "refused", "{r}");
        let blocker = &r["gpu_ineligible"]["blockers"][0];
        assert_eq!(blocker["kind"], "mode");
        assert_eq!(blocker["subject"], json!({"kind":"flag","name":flags[0]}));
        assert!(r["coverage"].is_null() && r["stats"].is_null(), "{r}");
        let r = run(check(&dir).args(flags), 0);
        assert_eq!(r["gpu_ineligible"]["outcome"], "cpu_fallback", "{r}");
        assert_eq!(
            r["gpu_ineligible"]["blockers"][0]["subject"]["name"],
            flags[0]
        );
    }
}

#[test]
fn trace_files_follow_a_counterexample_and_nothing_else() {
    let traces = ["--dump-trace-json", "t.json", "--dump-trace-tla", "T.tla"];
    for cpu in crate::harness::active_backends(&["interp", "jit", "rustc"]) {
        let dir = graph_model("Three");
        let r = run(check(&dir).cpu_backend_arg(cpu).args(traces), 12);
        assert_eq!(
            r["trace_dumps"],
            json!([{"format":"json","path":"t.json"},{"format":"tla","path":"T.tla"}])
        );
        // TLC's own POSTCONDITIONs write the files, which the report does not show as the spec's
        assert!(
            r.get("postcondition").is_none() && r["prints"] == json!([]),
            "{r}"
        );
        let trace: Value =
            serde_json::from_slice(&fs::read(dir.path().join("t.json")).unwrap()).unwrap();
        let step = |k: u64, line: Value| json!({"name":"Add","location":{"beginLine":5,"beginColumn":11,"endLine":5,"endColumn":39,"module":"Ring"},"context":{"k":k},"parameters":line});
        assert_eq!(
            trace,
            json!({"counterexample":{
                "action":[
                    [[1,{"x":0,"y":0}],step(1, json!(["k"])),[2,{"x":1,"y":0}]],
                    [[2,{"x":1,"y":0}],step(2, json!(["k"])),[3,{"x":3,"y":0}]]
                ],
                "state":[[1,{"x":0,"y":0}],[2,{"x":1,"y":0}],[3,{"x":3,"y":0}]]
            },"vars":["x","y"]}),
            "{cpu}"
        );
        let module = fs::read_to_string(dir.path().join("T.tla")).unwrap();
        assert!(
            module.starts_with("---- MODULE T ----\nLOCAL INSTANCE TLC\n\nCounterExample == \n\t")
        );
        assert!(module.ends_with("\n\n===="));

        // a passing check has no counterexample
        let dir = graph_model("Stuck");
        let r = run(check(&dir).cpu_backend_arg(cpu).args(traces), 0);
        assert!(r.get("trace_dumps").is_none(), "{r}");
        assert_eq!(files(&dir), ["Ring.cfg", "Ring.tla"]);
    }
    // TLC writes no file for an error evaluating the spec
    let dir = graph_model("Bad");
    let spec = fs::read_to_string(dir.path().join("Ring.tla")).unwrap();
    let spec = spec.replace(
        "Stuck ==",
        "Bad == IF x < 2 THEN TRUE ELSE x = \"a\"\nStuck ==",
    );
    fs::write(dir.path().join("Ring.tla"), spec).unwrap();
    let r = run(check(&dir).arg("--cpu").args(traces), 76);
    assert!(r.get("trace_dumps").is_none(), "{r}");
    assert_eq!(files(&dir), ["Ring.cfg", "Ring.tla"]);
}

/// A check that gives no answer leaves the files it was asked for as they were
#[test]
fn a_check_that_stops_leaves_no_dump() {
    let dir = model();
    fs::write(dir.path().join("states"), "before").unwrap();
    let before = files(&dir);
    let args = [
        "--dump-states",
        "states",
        "--dump-trace-json",
        "t.json",
        "--coverage",
    ];
    for stop in [
        // a table too small for the search
        &["--fp128", "--cpu-backend", "interp", "--spill", "s"][..],
        &["--cpu-backend", "interp", "--compact", "20"],
    ] {
        let r = run(check(&dir).args(args).args(stop), 1);
        assert_eq!(r["result"], "stopped");
        for key in ["coverage", "dump_states", "trace_dumps", "stats"] {
            assert!(r[key].is_null(), "{r}");
        }
    }
    // a search that writes its dump and then stops, on a print of no fixed form
    let spec = fs::read_to_string(dir.path().join("Ring.tla")).unwrap();
    let spec = spec.replace(
        "Inv ==",
        "Inv == x < 2 \\/ Print(TLCGet(\"spec\").actions, TRUE)\nOld ==",
    );
    fs::write(dir.path().join("Ring.tla"), spec).unwrap();
    fs::write(
        dir.path().join("Ring.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    )
    .unwrap();
    let r = run(check(&dir).args(args).arg("--cpu"), 1);
    assert_eq!(r["error"]["reason"], "unsupported", "{r}");
    assert_eq!(files(&dir), before);
    assert_eq!(
        fs::read_to_string(dir.path().join("states")).unwrap(),
        "before"
    );
}

#[test]
fn a_file_that_cannot_be_written_is_a_fault() {
    let dir = graph_model("Three");
    fs::write(dir.path().join("plain"), "").unwrap();
    for (args, what) in [
        (["--dump-dot", "missing/x.dot"], "the state dump"),
        (["--dump-states", "plain/x.dump"], "the state dump"),
        (["--dump-trace-json", "plain/x.json"], "the counterexample"),
        (["--dump-trace-tla", "missing/X.tla"], "the counterexample"),
        #[cfg(target_os = "linux")]
        (["--dump-states", "/dev/full"], "the state dump"),
    ] {
        for cpu in ["interp", "jit"] {
            let r = run(check(&dir).cpu_backend_arg(cpu).args(args), 1);
            assert_eq!(r["result"], "stopped", "{args:?}: {r}");
            assert_eq!(r["error"]["kind"], "runner");
            assert_eq!(r["error"]["reason"], "fault", "{args:?}: {r}");
            let message = r["error"]["message"].as_str().unwrap();
            assert!(
                message.starts_with(&format!("cannot write {what}: ")),
                "{message}"
            );
            for key in [
                "stats",
                "trace",
                "violation",
                "dump_dot",
                "dump_states",
                "trace_dumps",
            ] {
                assert!(r[key].is_null(), "{args:?}: {r}");
            }
        }
    }
    assert_eq!(files(&dir), ["Ring.cfg", "Ring.tla", "plain"]);
}

/// A write past the file size limit is an error the check reports, not a signal that ends it
#[cfg(target_os = "linux")]
#[test]
fn a_dump_past_the_file_size_limit_stops_the_check_with_a_report() {
    let dir = model();
    let spec = fs::read_to_string(dir.path().join("Ring.tla")).unwrap();
    fs::write(
        dir.path().join("Ring.tla"),
        spec.replace("(x + 1) % 3", "(x + 1) % 5000"),
    )
    .unwrap();
    let mut cmd = Command::new("sh");
    cmd.current_dir(dir.path())
        .args(["-c", "ulimit -f 40; exec \"$@\"", "sh"])
        .arg(env!("CARGO_BIN_EXE_warpspec"))
        .args(["check", "Ring.tla", "--json", "--cpu"]);
    let r = run(cmd.args(["--dump-states", "x.dump"]), 1);
    assert_eq!(r["error"]["reason"], "fault", "{r}");
    let message = r["error"]["message"].as_str().unwrap();
    assert!(
        message.starts_with("cannot write the state dump: x.dump: File too large"),
        "{message}"
    );
    assert!(r["stats"].is_null() && r["dump_states"].is_null(), "{r}");
    assert_eq!(files(&dir), ["Ring.cfg", "Ring.tla"]);
}

/// `--diff-trace` prints the last state whole where TLC's breadth-first checker does, and
/// leaves the JSON trace whole
#[test]
fn diff_trace_shows_what_each_step_changed() {
    let dir = graph_model("Three");
    let out = check_text(&dir)
        .args(["--cpu", "--diff-trace"])
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(12), "{out:?}");
    let text = String::from_utf8(out.stdout).unwrap();
    assert!(
        text.contains("<Initial predicate>\n/\\ x = 0\n/\\ y = 0\n\nState 2: <Add(1)>\n/\\ x = 1\n\nState 3: <Add(2)>\n/\\ x = 3\n/\\ y = 0\n"),
        "{text}"
    );
    let r = run(check(&dir).args(["--cpu", "--diff-trace"]), 12);
    assert_eq!(r["trace"][1]["vars"], json!({"x":1,"y":0}));
}

#[test]
fn usage_errors_exit_1_and_report_json_when_requested() {
    let dir = model();
    for args in [
        &["--cpu", "--gpu"][..],
        &["--cpu-backend", "auto", "--gpu"],
        &["--threads", "0"],
        &["--threads", "2147483648"],
        &["--threads", "many"],
        &["--int-bits", "0"],
        &["--int-bits", "33"],
        &["--tlc-ints", "--int-bits", "8"],
        &["--seq-words", "0"],
        &["--seq-words", "17"],
        &["--set-cap", "0"],
        &["--set-cap", "65"],
        &["--slots", "0"],
        &["--slots", "2^33"],
        &["--slots", "2^64"],
        &["--dfid", "0"],
        &["--dfid", "1"],
        &["--dfid", "3", "--continue"],
        &["--simulate", "--continue"],
        &["--generate", "--continue"],
        &["--simulate", "--generate"],
        &["--simulate", "--compact", "10"],
        &["--simulate", "--depth", "0"],
        &["--gpu", "--simulate", "--dump-dot", "x.dot"],
        &["--gpu", "--simulate", "--dump-states", "x.dump"],
        &["--gpu", "--simulate", "--coverage"],
        &["--gpu", "--generate", "--dump-dot", "x.dot"],
        &["--gpu", "--generate", "--dump-states", "x.dump"],
        &["--gpu", "--generate", "--coverage"],
        &["--seed", "5"],
        &["--generate", "--replay", "0"],
        &["--compact", "0"],
        &["--compact", "16", "--fp128"],
        &["--compact", "16", "--no-dense-bitmap"],
        &["--compact", "16", "--auto-ram", "1K"],
        &["--spill", "disk", "--auto-ram", "1K"],
        &["--slots", "16", "--auto-ram", "1K"],
        &["--frontier", "0"],
        &["--fp128", "--no-dense-bitmap"],
        &["--spill-ram", "512M"],
        &["--checkpoint", "x", "--gpu"],
        &["--dfid", "3", "--checkpoint", "save"],
        &["--checkpoint-interval", "10"],
        &["--build-only", "--no-cache"],
        &["--dump-trace-tla", "123.tla"],
        &["--cache-max", "bogus"],
        &["--gpu-device", "65536"],
        &["--cpu-backend", "bad"],
        &["--unsafe-symmetry-liveness"],
        &["--unknown"],
        &["--cpu-backend"],
        &["--threads"],
        &["--dfid"],
        &["--compact"],
        &["--spill"],
        &["--slots"],
        &["--lib"],
        &["--cache-dir"],
    ] {
        let r = run(check(&dir).args(args), 1);
        assert_eq!(r["result"], "stopped", "{args:?}: {r}");
        assert_eq!(r["error"]["kind"], "usage", "{args:?}: {r}");
        assert!(r["error"].get("reason").is_none(), "{args:?}: {r}");
        assert_eq!(r["prints"], json!([]));
    }
    assert_eq!(files(&dir), ["Ring.cfg", "Ring.tla"]);
    let text_out = check_text(&dir).args(["--cpu", "--gpu"]).output().unwrap();
    assert_eq!(text_out.status.code(), Some(1));
    assert!(text_out.stdout.is_empty());
    assert!(!text_out.stderr.is_empty());
}

#[test]
fn pcal_help_and_json_usage_errors_keep_their_contract() {
    let dir = model();
    let help = Command::new(env!("CARGO_BIN_EXE_warpspec"))
        .current_dir(dir.path())
        .args(["pcal", "--help"])
        .output()
        .unwrap();
    assert_eq!(help.status.code(), Some(0), "{help:?}");
    let help_text = String::from_utf8(help.stdout).unwrap();
    assert!(help_text.contains("Usage:"), "{help_text}");

    let err = Command::new(env!("CARGO_BIN_EXE_warpspec"))
        .current_dir(dir.path())
        .args(["pcal", "--json", "--wf", "--sf", "Ring.tla"])
        .output()
        .unwrap();
    assert_eq!(err.status.code(), Some(1), "{err:?}");
    let v: Value = serde_json::from_slice(&err.stdout).unwrap();
    assert_eq!(v["ok"], Value::Bool(false));
    assert_eq!(v["error"]["kind"], "options");
    assert!(v.get("result").is_none(), "{v}");
}

#[test]
fn backend_environment_and_precedence() {
    let dir = model();
    let key = "WARPSPEC_CPU_BACKEND";
    let r = run(check(&dir).env(key, "bogus"), 1);
    assert_eq!(r["error"]["kind"], "usage");
    assert!(r["error"]["message"].as_str().unwrap().contains(key));

    for (value, actual) in crate::harness::active_rows(
        [
            ("", "auto"),
            ("   ", "auto"),
            ("auto", "auto"),
            ("cranelift", "jit"),
            (" Tier0 ", "interp"),
            ("INTERPRETER", "interp"),
            ("interp", "interp"),
        ],
        |row| row.1,
    ) {
        let r = run(check(&dir).arg("--cpu").env(key, value), 0);
        assert_answered_by(&r, actual);
        assert_eq!(r["stats"]["distinct"], 3);
    }
    let r = run(
        check(&dir)
            .env(key, "bogus")
            .args(["--cpu", "--cpu-backend", "jit"]),
        0,
    );
    assert_eq!(r["cpu_backend"], "jit");
}

/// A check on the CPU fills the machine's cores by default, while `warpspec tlc` keeps TLC's
/// one worker unless `-workers` asks for more
#[test]
fn checks_default_to_a_worker_per_core_and_tlc_to_one() {
    let cores = std::thread::available_parallelism().unwrap().get();
    let dir = model();
    for engine in ["interp", "jit"] {
        for (flags, threads) in [
            (&[][..], cores),
            (&["--threads", "auto"], cores),
            (&["--threads", "1"], 1),
        ] {
            let r = run(
                check(&dir).arg("--cpu").cpu_backend_arg(engine).args(flags),
                0,
            );
            assert_eq!(r["threads"], threads, "{engine} {flags:?}: {r}");
            assert_eq!(r["stats"]["generated"], 4, "{r}");
            assert_eq!(r["stats"]["distinct"], 3, "{r}");
        }
    }
    for (flags, workers) in [
        (&[][..], "1 worker ".to_owned()),
        (&["-workers", "3"], "3 workers ".to_owned()),
    ] {
        let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .current_dir(dir.path())
            .arg("tlc")
            .args(flags)
            .args(["-deadlock", "Ring.tla"])
            .env("WARPSPEC_CPU_BACKEND", "interp")
            .output()
            .unwrap();
        let text = String::from_utf8(out.stdout).unwrap();
        assert_eq!(out.status.code(), Some(0), "{text}");
        assert!(
            text.contains(&format!("Model-Checking with {workers}on the CPU")),
            "{text}"
        );
        assert!(
            text.contains("4 states generated, 3 distinct states found"),
            "{text}"
        );
    }
}

/// The threads a check picks for itself only speed it up: a finalizer reads the totals and the
/// worker count of TLC's one worker, as with `--threads 1`, where threads the user asked for
/// are TLC's workers and leave the totals of a failure to their schedule
#[test]
fn default_threads_keep_the_answer_of_one_tlc_worker() {
    const SPEC: &str = r#"---- MODULE Ring ----
EXTENDS Naturals, TLC
VARIABLES x, y
vars == <<x, y>>
Init == x = 0 /\ y = 0
Next == \/ x < 60 /\ x' = x + 1 /\ y' = y
        \/ y < 60 /\ y' = y + 1 /\ x' = x
Inv == vars # <<40, 45>>
Total == [generated |-> TLCGet("generated"), distinct |-> TLCGet("distinct"),
          queue |-> TLCGet("queue"), worker |-> TLCGet("config").worker]
Show == [x |-> x, total |-> Total.distinct]
Post == PrintT(Total)
====
"#;
    let dir = model();
    fs::write(dir.path().join("Ring.tla"), SPEC).unwrap();
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    for finalizer in ["POSTCONDITION Post", "ALIAS Show"] {
        fs::write(dir.path().join("Ring.cfg"), format!("{cfg}{finalizer}\n")).unwrap();
        for engine in ["interp", "jit"] {
            let check = |threads: &[&str], code| {
                let args = ["--cpu", "--cpu-backend", engine];
                run(check(&dir).args(args).args(threads), code)
            };
            let one = check(&["--threads", "1"], 12);
            let default = check(&[], 12);
            assert_eq!(one["result"], "violation", "{one}");
            let [one_stop, default_stop] = [&one, &default].map(harness::continued_stop);
            assert_eq!(one_stop["distinct"], 3076, "{one}");
            for key in ["result", "prints", "postcondition", "trace"] {
                assert_eq!(default[key], one[key], "{engine} {finalizer} {key}");
            }
            for key in ["generated", "distinct", "queue"] {
                assert_eq!(default_stop[key], one_stop[key], "{engine} {key}");
            }
            let two = check(&["--threads", "2"], 1);
            assert_eq!(two["error"]["reason"], "unsupported", "{two}");
            assert!(two["stats"].is_null(), "{two}");
        }
    }
}

/// No count of threads keeps a check off the GPU, and the default still fills the cores of a
/// check that falls back to the CPU
#[test]
fn default_threads_leave_the_gpu_a_candidate() {
    let cores = std::thread::available_parallelism().unwrap().get();
    let dir = model();
    let off_gpu =
        |args: &[&str], code| run(check(&dir).args(args).env("WARPSPEC_NO_GPU", "1"), code);
    let named = |blocker: &Value| blocker["subject"]["name"].clone();
    for flags in [&[][..], &["--threads", "1"], &["--threads", "2"]] {
        let out = check(&dir)
            .arg("--gpu-report")
            .args(flags)
            .env("WARPSPEC_NO_GPU", "1")
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(0), "{out:?}");
        let report: Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(report["eligible"], true, "{flags:?}: {report}");
        assert_eq!(report["blockers"], json!([]), "{flags:?}: {report}");
    }

    // with no device, the machine is what stops a --gpu check
    for flags in [&["--gpu"][..], &["--gpu", "--threads", "2"]] {
        let r = off_gpu(flags, 1);
        assert_eq!(r["result"], "stopped", "{r}");
        let blocker = named(&r["gpu_ineligible"]["blockers"][0]);
        assert_eq!(blocker, "WARPSPEC_NO_GPU", "{r}");
        assert!(r["stats"].is_null(), "{r}");
    }
    for (flags, threads) in [(&[][..], cores), (&["--threads", "2"], 2)] {
        let r = off_gpu(flags, 0);
        assert_eq!(r["gpu_ineligible"]["outcome"], "cpu_fallback", "{r}");
        let blocker = named(&r["gpu_ineligible"]["blockers"][0]);
        assert_eq!(blocker, "WARPSPEC_NO_GPU", "{r}");
        assert_eq!(r["backend"], "cpu", "{r}");
        assert_eq!(r["threads"], threads, "{r}");
        assert_eq!(r["stats"]["generated"], 4, "{r}");
        assert_eq!(r["stats"]["distinct"], 3, "{r}");
    }

    // DFID has one worker, so the default count is not one it ignored
    let ignored = "--threads is ignored for DFID, which uses one worker";
    for (flags, noted) in [
        (&["--dfid", "4"][..], false),
        (&["--dfid", "4", "--threads", "2"], true),
    ] {
        let r = off_gpu(flags, 0);
        assert_eq!(r["threads"], 1, "{r}");
        let notes = r["notes"].as_array().unwrap();
        assert_eq!(notes.contains(&json!(ignored)), noted, "{r}");
    }
}

#[test]
fn cpu_storage_and_depth_are_resolved_before_device_selection() {
    let dir = model();
    let off_gpu = |args: &[&str]| {
        let mut cmd = check(&dir);
        cmd.env("WARPSPEC_NO_GPU", "1").args(args);
        cmd
    };
    // the flags both devices take reach the machine's GPU, and those of the CPU search alone
    // are refused before it
    for (flags, on_gpu) in [
        (&["--compact", "2^10"][..], true),
        (&["--compact", "2^10", "--slots", "1"], true),
        (&["--spill", "spill"], false),
        (&["--spill", "spill", "--spill-ram", "0"], false),
        (&["--auto-ram", "0"], false),
        (&["--fp128"], false),
        (&["--no-dense-bitmap"], true),
        (&["--dfid", "4"], false),
        (&["--slots", "2^6"], true),
        (&["--frontier", "1"], true),
        (&["--threads", "2"], true),
    ] {
        let refused = run(off_gpu(flags).arg("--gpu"), 1);
        assert_eq!(refused["gpu_ineligible"]["outcome"], "refused", "{refused}");
        let blocker = &refused["gpu_ineligible"]["blockers"][0];
        let (kind, subject) = match on_gpu {
            true => ("device", "WARPSPEC_NO_GPU"),
            false => ("mode", flags[0]),
        };
        assert_eq!(blocker["kind"], kind, "{refused}");
        assert_eq!(blocker["subject"]["name"], subject, "{refused}");
        match on_gpu {
            true => assert_eq!(refused["error"]["kind"], "gpu_unavailable"),
            false => assert_eq!(refused["error"]["reason"], "unsupported"),
        }
        assert!(refused["stats"].is_null());
        for cpu in crate::harness::active_backends(&["auto", "jit", "rustc"]) {
<<<<<<< HEAD
            let r = run(off_gpu(flags).args(["--cpu-backend", cpu]), 0);
||||||| 3e86a7b80
            let r = run(check(&dir).args(flags).args(["--cpu-backend", cpu]), 0);
=======
            let r = run(check(&dir).args(flags).cpu_backend_arg(cpu), 0);
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
            assert_answered_by(&r, cpu);
            if cpu == "auto" {
                assert_eq!(r["gpu_ineligible"]["outcome"], "cpu_fallback");
            } else {
                assert!(r["gpu_ineligible"].is_null());
            }
            assert_eq!(r["result"], "ok");
            // tier 0 searches before any storage is built, so only a compiled answer names one
            let kind = &r["runner"]["index"]["kind"];
            match flags {
                _ if r["cpu_backend"] == "interp" => assert!(kind.is_null(), "{r}"),
                ["--compact", ..] => assert_eq!(kind, "compact", "{r}"),
                ["--fp128"] => assert_eq!(kind, "wide", "{r}"),
                ["--threads" | "--frontier", ..] => assert_eq!(kind, "bitmap", "{r}"),
                ["--slots", ..] | ["--no-dense-bitmap"] => assert_eq!(kind, "narrow", "{r}"),
                ["--auto-ram", "0"] | ["--spill", _, "--spill-ram", "0"] => {
                    assert_eq!(kind, "spill", "{r}")
                }
                _ => {}
            }
            assert_eq!(
                r["stats"]["generated"],
                if flags[0] == "--dfid" { 7 } else { 4 }
            );
            assert_eq!(r["stats"]["distinct"], 3);
            assert_eq!(r["stats"]["depth"], 3);
        }
    }
}

#[test]
fn exhausted_storage_and_failed_writes_never_retry_with_defaults() {
    let dir = model();
    for cpu in crate::harness::active_backends(&["auto", "jit", "rustc"]) {
        let cmd = || {
            let mut c = check(&dir);
            c.cpu_backend_arg(cpu);
            c
        };
        let full = run(cmd().args(["--slots", "1"]), 1);
        assert_eq!(full["error"]["kind"], "capacity", "{full}");
        assert!(full["stats"].is_null());
        let broken = run(cmd().args(["--spill", "Ring.tla", "--spill-ram", "0"]), 1);
        assert_eq!(broken["error"]["reason"], "fault", "{broken}");
        assert!(broken["stats"].is_null());
        assert!(broken["trace"].is_null());
    }
}

#[test]
fn storage_preserves_a_violation_on_a_pruned_successor() {
    let dir = model();
    fs::write(
        dir.path().join("Ring.tla"),
        include_str!("../specs/regress/SpillFullPruned.tla").replace("SpillFullPruned", "Ring"),
    )
    .unwrap();
    fs::write(
        dir.path().join("Ring.cfg"),
        include_str!("../specs/regress/SpillFullPruned.cfg"),
    )
    .unwrap();
    for cpu in crate::harness::active_backends(&["interp", "jit", "rustc"]) {
        for flags in [
            &[][..],
            &["--compact", "16"],
            &["--dfid", "3"],
            &["--no-dense-bitmap"],
            &["--fp128"],
            &["--auto-ram", "0"],
            &["--spill", "disk", "--spill-ram", "0"],
            &["--threads", "4"],
        ] {
            let mut cmd = check(&dir);
            cmd.arg("--cpu").cpu_backend_arg(cpu).args(flags);
            if cpu == "interp"
                && matches!(
                    flags.first(),
                    Some(&("--compact" | "--auto-ram" | "--spill"))
                )
            {
                let r = run(&mut cmd, 1);
                assert_eq!(r["error"]["reason"], "unsupported");
                assert!(r["stats"].is_null());
                continue;
            }
            let r = run(&mut cmd, 12);
            assert_eq!(r["cpu_backend"], cpu);
            assert_eq!(harness::counts(&r), (64, 66, 2), "{r}");
            assert_eq!(r["violation"]["property"], "Inv");
            assert_eq!(
                r["trace"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .map(|step| step["vars"]["x"].as_u64().unwrap())
                    .collect::<Vec<_>>(),
                [0, 64]
            );
        }
    }
}

/// `--frontier` sizes a GPU search alone, so a level wider than it passes on a CPU, whatever the
/// engine and its storage, and the report says the search ignored it
#[test]
fn a_cpu_search_ignores_the_frontier_of_a_gpu_search() {
    let dir = model();
    fs::write(
        dir.path().join("Ring.tla"),
        "---- MODULE Ring ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' \\in 1..9\n====\n",
    )
    .unwrap();
    let note = json!("--frontier sizes the buffers of a GPU search, so the CPU search ignored it");
    let noted = |r: &Value| r["notes"].as_array().unwrap().contains(&note);
    for cpu in crate::harness::active_backends(&["auto", "interp", "jit", "rustc"]) {
        for flags in [
            &[][..],
            &["--threads", "4"],
            &["--no-dense-bitmap"],
            &["--fp128"],
            &["--compact", "1024"],
            &["--spill", "disk", "--spill-ram", "0"],
        ] {
            if cpu == "interp" && matches!(flags, ["--compact" | "--spill", ..]) {
                continue;
            }
            let mut cmd = check(&dir);
            cmd.env("WARPSPEC_NO_GPU", "1")
                .args(["--cpu-backend", cpu])
                .args(flags);
            assert!(!noted(&run(&mut cmd, 0)), "{cpu} {flags:?}");
            let r = run(cmd.args(["--frontier", "4"]), 0);
            assert_answered_by(&r, cpu);
            assert_eq!(harness::counts(&r), (10, 91, 2), "{cpu} {flags:?}: {r}");
            assert!(noted(&r), "{cpu} {flags:?}: {r}");
        }
    }
    let r = run(check(&dir).args(["--cpu", "--frontier", "4"]), 1);
    assert_eq!(r["error"]["kind"], "usage", "{r}");
}

#[test]
fn check_options_reach_the_search_and_report() {
    let dir = model();
    fs::write(
        dir.path().join("Inv.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    )
    .unwrap();
    let r = run(check(&dir).args(["Inv.cfg", "--cpu", "--threads", "1"]), 12);
    assert_eq!(r["violation"]["property"], "Inv");
    assert_eq!(r["trace"].as_array().unwrap().len(), 3);
    let r = run(check(&dir).args(["Inv.cfg", "--cpu", "--no-trace"]), 12);
    assert_eq!(r["violation"]["property"], "Inv");
    assert_eq!(r.get("trace"), Some(&Value::Null));

    // --no-deadlock suppresses exit 11 on a deadlocking spec
    fs::write(
        dir.path().join("Dead.tla"),
        "---- MODULE Dead ----\nVARIABLE x\nInit == x = 0\nNext == x = 1 /\\ x' = 1\n====\n",
    )
    .unwrap();
    fs::write(dir.path().join("Dead.cfg"), "INIT Init\nNEXT Next\n").unwrap();
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_warpspec"));
    cmd.current_dir(dir.path())
        .args(["check", "Dead.tla", "--json", "--cpu"])
        .env_remove("WARPSPEC_CPU_BACKEND")
        .env_remove("WARPSPEC_CACHE_DIR")
        .env_remove("WARPSPEC_CACHE_MAX")
        .env_remove("WARPSPEC_CODE_CACHE_MAX")
        .env_remove("WARPSPEC_LIVE_SPILL_RAM")
        .env_remove("WARPSPEC_CUDA_BACKEND");
    assert_eq!(run(&mut cmd, 11)["result"], "deadlock");
    assert_eq!(run(cmd.arg("--no-deadlock"), 0)["result"], "ok");

    // --lib resolves a module located outside the spec directory
    let extra = tempfile::tempdir().unwrap();
    fs::write(
        extra.path().join("Helper.tla"),
        "---- MODULE Helper ----\nVal == 0\n====\n",
    )
    .unwrap();
    fs::write(
        dir.path().join("UsesLib.tla"),
        "---- MODULE UsesLib ----\nEXTENDS Helper\nVARIABLE x\nInit == x = Val\nNext == x' = x\n====\n",
    )
    .unwrap();
    fs::write(dir.path().join("UsesLib.cfg"), "INIT Init\nNEXT Next\n").unwrap();
    let lib_cmd = || {
        let mut c = Command::new(env!("CARGO_BIN_EXE_warpspec"));
        c.current_dir(dir.path())
            .args(["check", "UsesLib.tla", "--json", "--cpu"])
            .env_remove("WARPSPEC_CPU_BACKEND")
            .env_remove("WARPSPEC_CACHE_DIR")
            .env_remove("WARPSPEC_CACHE_MAX")
            .env_remove("WARPSPEC_CODE_CACHE_MAX")
            .env_remove("WARPSPEC_LIVE_SPILL_RAM")
            .env_remove("WARPSPEC_CUDA_BACKEND");
        c
    };
    assert_eq!(run(&mut lib_cmd(), 150)["result"], "stopped");
    assert_eq!(
        run(lib_cmd().arg("--lib").arg(extra.path()), 0)["result"],
        "ok"
    );

    // --skip-liveness skips a violated temporal PROPERTY
    fs::write(
        dir.path().join("Live.tla"),
        "---- MODULE Live ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 2\nProp == <>(x = 2)\n====\n",
    )
    .unwrap();
    fs::write(
        dir.path().join("Live.cfg"),
        "INIT Init\nNEXT Next\nPROPERTY Prop\n",
    )
    .unwrap();
    let live_cmd = || {
        let mut c = Command::new(env!("CARGO_BIN_EXE_warpspec"));
        c.current_dir(dir.path())
            .args(["check", "Live.tla", "--json", "--cpu"])
            .env_remove("WARPSPEC_CPU_BACKEND")
            .env_remove("WARPSPEC_CACHE_DIR")
            .env_remove("WARPSPEC_CACHE_MAX")
            .env_remove("WARPSPEC_CODE_CACHE_MAX")
            .env_remove("WARPSPEC_LIVE_SPILL_RAM")
            .env_remove("WARPSPEC_CUDA_BACKEND");
        c
    };
    assert_eq!(run(&mut live_cmd(), 13)["result"], "violation");
    assert_eq!(run(live_cmd().arg("--skip-liveness"), 0)["result"], "ok");

    // compile options (--tlc-ints, --int-bits, --seq-words, --set-cap) reach compilation cleanly
    let r = run(
        check(&dir).args([
            "--cpu",
            "--cpu-backend",
            "jit",
            "--tlc-ints",
            "--seq-words",
            "2",
            "--set-cap",
            "8",
        ]),
        0,
    );
    assert_eq!(r["cpu_backend"], "jit");
    let r = run(
        check(&dir).args(["--cpu", "--cpu-backend", "jit", "--int-bits", "8"]),
        0,
    );
    assert_eq!(r["cpu_backend"], "jit");
}

#[test]
fn refusals_never_run_the_search() {
    let dir = model();
    fs::write(
        dir.path().join("Ring.tla"),
        r#"---- MODULE Ring ----
EXTENDS Naturals, TLC
ASSUME PrintT("startup")
VARIABLE x
Init == x = 0
Next == PrintT("search") /\ x' = (x + 1) % 3
====
"#,
    )
    .unwrap();
    let control = run(check(&dir).args(["--cpu-backend", "interp"]), 0);
    assert_eq!(
        control["prints"],
        json!(["\"startup\"", "\"search\"", "\"search\"", "\"search\""])
    );
    let gpu = run(check(&dir).arg("--gpu"), 1);
    assert_eq!(gpu["prints"], json!(["\"startup\""]));
    let forced_jit = run(check(&dir).args(["--cpu-backend", "jit"]), 1);
    assert_eq!(forced_jit["result"], "stopped");
    assert_eq!(forced_jit["prints"], json!(["\"startup\""]));
    let spill = run(check(&dir).args(["--spill", "disk"]), 1);
    assert_eq!(spill["prints"], json!(["\"startup\""]));

    // --gpu still preserves startup prints when startup settles on a false ASSUME
    fs::write(
        dir.path().join("Settled.tla"),
        "---- MODULE Settled ----\nEXTENDS TLC\nASSUME PrintT(\"startup\") /\\ FALSE\nVARIABLE x\nInit == x = 0\nNext == x' = x\n====\n",
    )
    .unwrap();
    fs::write(dir.path().join("Settled.cfg"), "INIT Init\nNEXT Next\n").unwrap();
    let mut settled = Command::new(env!("CARGO_BIN_EXE_warpspec"));
    settled
        .current_dir(dir.path())
        .args(["check", "Settled.tla", "--json", "--gpu"])
        .env_remove("WARPSPEC_CPU_BACKEND")
        .env_remove("WARPSPEC_CACHE_DIR")
        .env_remove("WARPSPEC_CACHE_MAX")
        .env_remove("WARPSPEC_CODE_CACHE_MAX")
        .env_remove("WARPSPEC_LIVE_SPILL_RAM")
        .env_remove("WARPSPEC_CUDA_BACKEND");
    let settled_gpu = run(&mut settled, 1);
    assert_eq!(settled_gpu["result"], "stopped");
    let message = settled_gpu["error"]["message"].as_str().unwrap();
    assert!(
        message.starts_with("startup settled the check before the GPU search: Assumption line 3"),
        "{message}"
    );
    assert_eq!(settled_gpu["prints"], json!(["\"startup\""]));
}

/// A cfg on a pipe reads as empty the second time, so a refusal that depends on the cfg must
/// come from what startup read
#[cfg(unix)]
#[test]
fn a_cfg_that_reads_only_once_keeps_its_refusals() {
    use std::{io::Write, process::Stdio};
    let dir = model();
    let spec = "---- MODULE Ring ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\n\
                Next == x' = (x + 1) % 3\nShown == [y |-> TLCGet(\"distinct\")]\nSeen == x\n\
                ====\n";
    fs::write(dir.path().join("Ring.tla"), spec).unwrap();
    let base = "INIT Init\nNEXT Next\n";
    let piped = |cfg: &str, args: &[&str], code| {
        let mut cmd = check(&dir);
        cmd.arg("/dev/stdin").args(args).env("WARPSPEC_NO_GPU", "1");
        cmd.stdin(Stdio::piped()).stdout(Stdio::piped());
        let mut child = cmd.spawn().unwrap();
        let mut stdin = child.stdin.take().unwrap();
        stdin.write_all(cfg.as_bytes()).unwrap();
        drop(stdin);
        let out = child.wait_with_output().unwrap();
        assert_eq!(out.status.code(), Some(code), "{cmd:?}: {out:?}");
        serde_json::from_slice::<Value>(&out.stdout).unwrap()
    };
    let dot = ["--cpu-backend", "jit", "--dump-dot", "graph.dot"];
    let cases = [
        (
            "ALIAS Shown\n",
            &dot[..],
            "the cfg's ALIAS labels each node of a DOT state graph",
        ),
        (
            "VIEW Seen\n",
            &["--compact", "16"],
            "--compact under the cfg's VIEW is not supported",
        ),
    ];
    for (line, args, why) in cases {
        let v = piped(&format!("{base}{line}"), args, 1);
        assert_eq!(v["result"], "stopped", "{v}");
        assert_eq!(v["error"]["kind"], "generation", "{v}");
        assert_eq!(v["error"]["reason"], "unsupported", "{v}");
        let message = v["error"]["message"].as_str().unwrap();
        assert!(message.starts_with(why), "{message}");
        assert!(!dir.path().join("graph.dot").exists());
        // the same options answer without the cfg line that refuses them
        let v = piped(base, args, 0);
        assert_eq!(v["stats"]["distinct"], 3, "{v}");
        let _ = fs::remove_file(dir.path().join("graph.dot"));
    }
}

#[test]
fn environment_policies_cannot_be_silently_ignored() {
    let dir = model();
    for (key, value) in [
        ("WARPSPEC_CACHE_DIR", "cache"),
        ("WARPSPEC_CACHE_MAX", "2GiB"),
        ("WARPSPEC_CODE_CACHE_MAX", "0"),
        ("WARPSPEC_LIVE_SPILL_RAM", "512M"),
    ] {
        let r = run(check(&dir).env(key, value), 0);
        assert_eq!(r["result"], "ok", "{key}={value}: {r}");
        assert_eq!(r["stats"]["distinct"], 3);
    }
    for flag in [
        &["--cache-dir", "cache"][..],
        &["--cache-max", "unlimited"],
        &["--no-cache"],
    ] {
        let r = run(
            check(&dir)
                .args(flag)
                .args(["--cpu-backend", "jit", "--fp128"]),
            0,
        );
        assert_eq!(r["runner"]["index"]["kind"], "wide", "{r}");
        assert_eq!(r["stats"]["distinct"], 3);
    }
    // whitespace-only values are treated as unset
    for key in [
        "WARPSPEC_CACHE_MAX",
        "WARPSPEC_CODE_CACHE_MAX",
        "WARPSPEC_LIVE_SPILL_RAM",
        "WARPSPEC_CUDA_BACKEND",
    ] {
        let r = run(
            check(&dir)
                .args(["--cpu", "--cpu-backend", "jit"])
                .env(key, "   "),
            0,
        );
        assert_eq!(r["result"], "ok", "{key}: {r}");
    }
    // --cpu never reads the CUDA compiler, so only automatic selection shows that a blank one
    // is unset
    let unset = run(&mut check(&dir), 0);
    let blank = run(check(&dir).env("WARPSPEC_CUDA_BACKEND", "   "), 0);
    for r in [&unset, &blank] {
        assert_eq!(r["result"], "ok", "{r}");
        assert_eq!(r["stats"]["distinct"], 3, "{r}");
        assert_eq!(r["stats"]["generated"], 4, "{r}");
    }
    assert_eq!(blank["gpu_ineligible"], unset["gpu_ineligible"]);
    // --cpu ignores WARPSPEC_CUDA_BACKEND
    let cpu_run = run(
        check(&dir)
            .env("WARPSPEC_CUDA_BACKEND", "bogus")
            .arg("--cpu"),
        0,
    );
    assert_eq!(cpu_run["result"], "ok");

    // a value a setting cannot read leaves the default, and a note names both
    for (key, value) in [
        ("WARPSPEC_CACHE_MAX", "5Q"),
        ("WARPSPEC_CODE_CACHE_MAX", "5Q"),
        ("WARPSPEC_LIVE_SPILL_RAM", "5Q"),
        ("WARPSPEC_CUDA_BACKEND", "oxide"),
        ("WARPSPEC_TIER0", "maybe"),
        ("WARPSPEC_TIER0_RACE", "maybe"),
        ("WARPSPEC_TIER0_MAX_MS", "-1"),
        ("WARPSPEC_TIER0_MAX_STATES", "many"),
        ("WARPSPEC_COMPILE_MAX_MS", "1s"),
        ("WARPSPEC_PROGRESS_INTERVAL", "0"),
    ] {
        let named = |text: &str| text.contains(key) && text.contains(&format!("{value:?}"));
        let r = run(check(&dir).env(key, value), 0);
        assert_eq!(r["result"], "ok", "{key}: {r}");
        assert_eq!(r["stats"]["distinct"], 3, "{key}: {r}");
        let notes = r["notes"].as_array().unwrap().iter();
        let notes = notes.filter(|n| n.as_str().is_some_and(named)).count();
        assert_eq!(notes, 1, "{key}: {r}");

        let out = tlc(&dir).env(key, value).output().unwrap();
        assert_eq!(out.status.code(), Some(0), "{key}: {out:?}");
        let (stdout, stderr) = (
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr),
        );
        // `warpspec tlc` may search on a GPU, so it reads the CUDA compiler too
        assert_eq!(stderr.lines().filter(|l| named(l)).count(), 1, "{stderr}");
        assert!(!stdout.contains(key), "{stdout}");
    }
    // where a value chooses the engine, no default stands in for it
    for (flag, key) in [
        (None, "WARPSPEC_CPU_BACKEND"),
        (Some("--gpu"), "WARPSPEC_CUDA_BACKEND"),
    ] {
        let r = run(check(&dir).args(flag).env(key, "bad"), 1);
        assert_eq!(r["result"], "stopped", "{key}: {r}");
        assert_eq!(r["error"]["kind"], "usage", "{key}: {r}");
        assert!(
            r["error"]["message"].as_str().unwrap().contains(key),
            "{key}: {r}"
        );
    }
}

/// 0.4.0 ran each search in a child process under `WARPSPEC_ISOLATE_RUNNER=1`. Searches run
/// inside warpspec now, so the check says once that the variable does nothing
#[test]
fn the_retired_isolation_setting_is_named_once() {
    let dir = model();
    for value in ["1", "0"] {
        let named = |text: &str| text.matches("WARPSPEC_ISOLATE_RUNNER").count();
        let set = |cmd: &mut Command| {
            cmd.env("WARPSPEC_ISOLATE_RUNNER", value);
            cmd.output().unwrap()
        };
        let text = |bytes: &[u8]| String::from_utf8_lossy(bytes).into_owned();
        let out = set(&mut check(&dir));
        assert_eq!(out.status.code(), Some(0), "{out:?}");
        assert_eq!(named(&text(&out.stdout)), 1, "{out:?}");
        let out = set(&mut tlc(&dir));
        assert_eq!(out.status.code(), Some(0), "{out:?}");
        assert_eq!(named(&text(&out.stderr)), 1, "{out:?}");
        assert_eq!(named(&text(&out.stdout)), 0, "{out:?}");
    }
}

#[test]
fn continued_initial_totals_follow_the_raising_operation() {
    let dir = model();
    for (site, x, expr, generated) in [
        ("INVARIANT", 1, "<<1>>[x+4]", 4),
        ("CONSTRAINT", 2, "<<1>>[x+4]", 4),
        ("INVARIANT", 1, "1 \\div 0", 2),
    ] {
        fs::write(
            dir.path().join("Ring.tla"),
            format!(
                r#"---- MODULE Ring ----
EXTENDS Naturals
VARIABLE x
Init == x \in 0..3
Next == x' = x
Earlier == x # 0
Bad == IF x = {x} THEN {expr} = 1 ELSE TRUE
====
"#
            ),
        )
        .unwrap();
        for earlier in ["", "INVARIANT Earlier"] {
            fs::write(
                dir.path().join("Ring.cfg"),
                format!("INIT Init NEXT Next {earlier} {site} Bad"),
            )
            .unwrap();
            for backend in ["auto", "interp"] {
                let report = run(
                    check(&dir)
                        .args(["--cpu", "--continue"])
                        .cpu_backend_arg(backend),
                    75,
                );
                let totals = harness::continued_stop(&report);
                assert_eq!(totals["generated"], generated, "{report}");
                assert_eq!(totals["distinct"], 2, "{report}");
                assert_eq!(totals["queue"], 2, "{report}");
                if !earlier.is_empty() {
                    assert_eq!(report["invariants_before_stop"], json!(["Earlier"]));
                    assert_eq!(report["violations"][0]["states"], 1);
                }
                let reason = report["error"]["message"].as_str().unwrap();
                assert!(
                    reason.contains(if generated == 4 {
                        "out of bounds"
                    } else {
                        "\\div is 0"
                    }),
                    "{report}"
                );
            }
        }
    }
}

#[test]
fn continued_diagnostics_are_not_search_violations() {
    let dir = model();
    for (next, inv, cfg, code, earlier) in [
        (
            "x' = 1 \\/ x' = <<1>>[x+4]",
            "x # 1",
            "CONSTRAINT Keep",
            75,
            json!(["Inv"]),
        ),
        (
            "x = 0 /\\ x' \\in {1,2}",
            "IF x = 1 THEN <<1>>[x+4] = 1 ELSE x # 2",
            "",
            255,
            json!([]),
        ),
    ] {
        fs::write(dir.path().join("Ring.tla"),format!("---- MODULE Ring ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == {next}\nKeep == x # 1\nInv == {inv}\n====\n")).unwrap();
        fs::write(
            dir.path().join("Ring.cfg"),
            format!("INIT Init NEXT Next INVARIANT Inv {cfg} CHECK_DEADLOCK FALSE"),
        )
        .unwrap();
        for backend in ["auto", "interp"] {
            let report = run(
                check(&dir)
                    .args(["--cpu", "--continue"])
                    .cpu_backend_arg(backend),
                code,
            );
            assert_eq!(report["invariants_before_stop"], earlier, "{report}");
            assert_eq!(harness::continued_stop(&report)["generated"], 2);
            assert!(
                report["error"]["message"]
                    .as_str()
                    .unwrap()
                    .contains("out of bounds"),
                "{report}"
            );
            if code == 75 {
                let failure = &report["failures_before_stop"][0];
                assert_eq!(failure["states"], 1);
                assert_eq!(failure["trace"][1]["vars"]["x"], 1);
            } else {
                assert_eq!(report["trace"][1]["vars"]["x"], 1);
                assert_eq!(report["violations"].as_array().unwrap().len(), 1);
            }
        }
    }
}

#[cfg(target_os = "linux")]
#[test]
fn a_failed_user_log_preserves_the_state_dump() {
    let dir = model();
    fs::write(dir.path().join("Ring.tla"), "---- MODULE Ring ----\nEXTENDS TLC\nVARIABLE x\nASSUME PrintT(\"startup\")\nInit == x = 0\nNext == x' = x\n====\n").unwrap();
    let dump = dir.path().join("states.dump");
    fs::write(&dump, "before").unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
        .current_dir(dir.path())
        .args([
            "tlc",
            "--cpu-backend",
            "interp",
            "-dump",
            "states",
            "-userFile",
            "/dev/full",
            "Ring",
        ])
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(1), "{out:?}");
    let text = String::from_utf8(out.stdout).unwrap();
    assert!(
        text.contains("No space left") && !text.contains("states generated"),
        "{text}"
    );
    assert_eq!(fs::read(dump).unwrap(), b"before");
}

/// A model that prints `startup` before its search and `search` at each of its 12 steps, whose
/// trace file is longer than one block of a file size limit where its dump is not
#[cfg(target_os = "linux")]
fn printing_model(startup: &str, search: &str) -> TempDir {
    let dir = model();
    fs::write(
        dir.path().join("Ring.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    )
    .unwrap();
    fs::write(
        dir.path().join("Ring.tla"),
        format!("---- MODULE Ring ----\nEXTENDS Naturals, TLC\nVARIABLE x\nASSUME PrintT(\"{startup}\")\nInit == x = 0\nNext == PrintT(\"{search}\") /\\ x' = x + 1\nInv == x < 12\n====\n"),
    )
    .unwrap();
    dir
}

/// `warpspec tlc` writing the trace of [`printing_model`] and its prints to `prints.log`,
/// under a file size limit of `blocks`
#[cfg(target_os = "linux")]
fn logged(dir: &TempDir, blocks: &str, dump: bool) -> Command {
    let mut cmd = Command::new("sh");
    cmd.current_dir(dir.path())
        .args(["-c", "ulimit -f \"$1\"; shift; exec \"$@\"", "sh", blocks])
        .arg(env!("CARGO_BIN_EXE_warpspec"))
        .args(["tlc", "--cpu-backend", "interp"]);
    if dump {
        cmd.args(["-dump", "states"]);
    }
    cmd.args(["-userFile", "prints.log"])
        .args(["-dumpTrace", "json", "trace.json", "Ring"]);
    cmd
}

/// Whether live progress wrote the startup prints first or the answer did, a failed commit
/// leaves them once and nothing the search printed
#[cfg(target_os = "linux")]
#[test]
fn a_failed_commit_leaves_only_startup_prints_in_the_user_file() {
    for dump in [true, false] {
        for interval in ["3600", "0.00001"] {
            let dir = printing_model("startup", "search");
            fs::write(dir.path().join("states.dump"), "before").unwrap();
            let out = logged(&dir, "1", dump)
                .env("WARPSPEC_PROGRESS_INTERVAL", interval)
                .output()
                .unwrap();
            assert_eq!(out.status.code(), Some(1), "{dump} {interval}: {out:?}");
            let text = String::from_utf8(out.stdout).unwrap();
            assert!(
                text.contains("cannot commit the check's writes: File too large"),
                "{text}"
            );
            assert!(!text.contains("is violated"), "{text}");
            let prints = fs::read_to_string(dir.path().join("prints.log")).unwrap();
            assert_eq!(prints, "\"startup\"\n", "{dump} {interval}");
            assert_eq!(
                fs::read_to_string(dir.path().join("states.dump")).unwrap(),
                "before"
            );
        }
    }
}

#[cfg(target_os = "linux")]
#[test]
fn a_failed_user_file_write_leaves_no_trace_file() {
    let long = "p".repeat(2000);
    for dump in [true, false] {
        // the search's prints pass the limit, or the startup's alone do
        for (startup, search, kept) in [("startup", &*long, "\"startup\"\n"), (&long, "s", "")] {
            let dir = printing_model(startup, search);
            fs::write(dir.path().join("states.dump"), "before").unwrap();
            let out = logged(&dir, "1", dump).output().unwrap();
            assert_eq!(out.status.code(), Some(1), "{dump}: {out:?}");
            let text = String::from_utf8(out.stdout).unwrap();
            assert!(text.contains("File too large"), "{text}");
            assert!(!text.contains("is violated"), "{text}");
            let prints = fs::read_to_string(dir.path().join("prints.log")).unwrap();
            assert_eq!(prints, kept, "{dump}");
            assert!(!dir.path().join("trace.json").exists(), "{dump}");
            assert_eq!(
                fs::read_to_string(dir.path().join("states.dump")).unwrap(),
                "before"
            );
        }
    }
}

/// A pipe cannot give back what it took, so it takes the search's prints only once the
/// commit succeeded
#[cfg(target_os = "linux")]
#[test]
fn a_user_file_that_is_a_pipe_takes_the_search_prints_after_the_commit() {
    for dump in [true, false] {
        for (blocks, code) in [("1", 1), ("unlimited", 12)] {
            let dir = printing_model("startup", "search");
            let pipe = dir.path().join("prints.log");
            let made = Command::new("mkfifo").arg(&pipe).status().unwrap();
            assert!(made.success());
            let reader = std::thread::spawn(move || fs::read_to_string(pipe).unwrap());
            let out = logged(&dir, blocks, dump).output().unwrap();
            assert_eq!(out.status.code(), Some(code), "{dump}: {out:?}");
            let prints = reader.join().unwrap();
            let mut expected = "\"startup\"\n".to_owned();
            if code == 12 {
                // as TLC does, the 12 steps print in the search, again as the trace of the false
                // invariant is recovered and again as its counterexample is built
                expected += &"\"search\"\n".repeat(3 * 12);
                expected += "\"CounterExample written: trace.json\"\n";
            }
            assert_eq!(prints, expected, "{dump} {blocks}");
            assert_eq!(dir.path().join("states.dump").exists(), dump && code == 12);
        }
    }
}

#[cfg(target_os = "linux")]
#[test]
fn a_failed_file_commit_restores_the_state_dump() {
    let dir = model();
    let dump = dir.path().join("states.dump");
    fs::write(&dump, "before").unwrap();
    // the state dump fits in one block, but the trace exceeds the file size limit
    fs::write(
        dir.path().join("Ring.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    )
    .unwrap();
    fs::write(dir.path().join("Ring.tla"), "---- MODULE Ring ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = x + 1\nInv == x < 12\n====\n").unwrap();
    let r = run(
        Command::new("sh")
            .current_dir(dir.path())
            .args(["-c", "ulimit -f 1; exec \"$@\"", "sh"])
            .arg(env!("CARGO_BIN_EXE_warpspec"))
            .args([
                "check",
                "Ring.tla",
                "--json",
                "--cpu-backend",
                "interp",
                "--dump-states",
                "states.dump",
                "--dump-trace-json",
                "trace.json",
            ]),
        1,
    );
    assert_eq!(r["error"]["reason"], "fault", "{r}");
    assert!(
        r["error"]["message"]
            .as_str()
            .unwrap()
            .contains("cannot commit the check's writes"),
        "{r}"
    );
    assert!(r["stats"].is_null() && r["dump_states"].is_null());
    assert_eq!(fs::read(dump).unwrap(), b"before");
    fs::write(dir.path().join("trace.json"), "before").unwrap();
    let r = run(
        check(&dir).args([
            "--cpu-backend",
            "interp",
            "--dump-states",
            "/dev/full",
            "--dump-trace-json",
            "trace.json",
        ]),
        1,
    );
    assert_eq!(r["error"]["reason"], "fault", "{r}");
    assert_eq!(fs::read(dir.path().join("trace.json")).unwrap(), b"before");
}

/// A trace file is there whole or not at all: one that passes the file size limit, or that a
/// later write fails after, leaves the path as it was and nothing beside it
#[cfg(unix)]
#[test]
fn a_failed_trace_write_leaves_no_partial_file() {
    const LAST: u64 = 40;
    let dir = model();
    let at = |name: &str| dir.path().join(name);
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    fs::write(at("Ring.cfg"), cfg).unwrap();
    // `Post` reads the finished search, as a constant definition would write at startup
    let spec = |last: u64| {
        let text = format!(
            "---- MODULE Ring ----\nEXTENDS Naturals, Json, TLC\nVARIABLE x\nInit == x = 0\nNext == x' = x + 1\nInv == x < {last}\nPost == TLCGet(\"distinct\") > 0 /\\ JsonSerialize(\"post.json\", [i \\in 1..2000 |-> i])\n====\n"
        );
        fs::write(at("Ring.tla"), text).unwrap();
    };
    let capped = |blocks: &str, cpu: &str, flag: &str, name: &str| {
        let mut cmd = Command::new("sh");
        cmd.current_dir(dir.path())
            .args(["-c", "ulimit -f \"$1\"; shift; exec \"$@\"", "sh", blocks])
            .arg(harness::program(cpu))
            .args(["check", "Ring.tla", "--json", "--no-cache"])
            .args([flag, name])
            .cpu_backend_arg(cpu);
        cmd
    };
    let refused = |cmd: &mut Command, context: &str| {
        let r = run(cmd, 1);
        assert_eq!(r["result"], "stopped", "{context}: {r}");
        assert_eq!(r["error"]["reason"], "fault", "{context}: {r}");
        let message = r["error"]["message"].as_str().unwrap();
        assert!(
            message.starts_with("cannot commit the check's writes: File too large"),
            "{context}: {message}"
        );
        for key in ["stats", "trace", "violation", "trace_dumps"] {
            assert!(r[key].is_null(), "{context}: {r}");
        }
    };

    spec(LAST);
    for (flag, name) in [
        ("--dump-trace-json", "trace.json"),
        ("--dump-trace-tla", "Trace.tla"),
    ] {
        for cpu in ["interp", "jit"] {
            let context = format!("{flag} on {cpu}");
            refused(&mut capped("1", cpu, flag, name), &context);
            assert_eq!(files(&dir), ["Ring.cfg", "Ring.tla"], "{context}");

            fs::write(at(name), "before").unwrap();
            refused(&mut capped("1", cpu, flag, name), &context);
            assert_eq!(fs::read_to_string(at(name)).unwrap(), "before");
            assert_eq!(files(&dir).len(), 3, "{context}: {:?}", files(&dir));

            // the same check with room for the file replaces it whole
            let r = run(&mut capped("unlimited", cpu, flag, name), 12);
            assert_eq!(r["trace_dumps"][0]["path"], name, "{r}");
            assert_eq!(files(&dir).len(), 3, "{context}: {:?}", files(&dir));
            let text = fs::read_to_string(at(name)).unwrap();
            if name == "trace.json" {
                let state = |x: u64| json!([x + 1, {"x": x}]);
                let next = json!({"name":"Next","location":{"beginLine":5,"beginColumn":9,"endLine":5,"endColumn":18,"module":"Ring"}});
                let steps = (0..LAST).map(|x| json!([state(x), next, state(x + 1)]));
                assert_eq!(
                    serde_json::from_str::<Value>(&text).unwrap(),
                    json!({
                        "counterexample": {
                            "action": steps.collect::<Vec<_>>(),
                            "state": (0..=LAST).map(state).collect::<Vec<_>>(),
                        },
                        "vars": ["x"],
                    })
                );
            } else {
                assert!(text.starts_with("---- MODULE Trace ----\n"), "{text}");
                assert!(text.ends_with("\n\n===="), "{text}");
            }
            fs::remove_file(at(name)).unwrap();
        }
    }

    // the trace fits, and the POSTCONDITION's own file after it does not
    spec(1);
    fs::write(at("Ring.cfg"), format!("{cfg}POSTCONDITION Post\n")).unwrap();
    let post = ["Ring.cfg", "Ring.tla", "post.json"];
    for before in [None, Some("before")] {
        if let Some(text) = before {
            fs::write(at("trace.json"), text).unwrap();
        }
        refused(
            &mut capped("1", "interp", "--dump-trace-json", "trace.json"),
            "a later write",
        );
        assert_eq!(fs::read_to_string(at("trace.json")).ok().as_deref(), before);
        let expected = post.into_iter().chain(before.map(|_| "trace.json"));
        assert_eq!(files(&dir), expected.collect::<Vec<_>>());
    }
}

#[cfg(unix)]
#[test]
fn trace_permissions_are_checked_in_the_postcondition() {
    use std::os::unix::fs::PermissionsExt;
    let dir = model();
    fs::write(
        dir.path().join("Ring.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    )
    .unwrap();
    for (format, post, flag) in [
        ("json", "_JsonTrace", "--dump-trace-json"),
        ("tla", "_TLAPlusCounterExample", "--dump-trace-tla"),
    ] {
        let name = format!("Trace.{format}");
        let path = dir.path().join(&name);
        fs::write(&path, "before").unwrap();
        for mode in [0o444, 0o644] {
            fs::set_permissions(&path, fs::Permissions::from_mode(mode)).unwrap();
            // root can open a read-only file, as Java can under the same account
            let denied = fs::OpenOptions::new().write(true).open(&path).is_err();
            let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
                .current_dir(dir.path())
                .args([
                    "tlc",
                    "--cpu-backend",
                    "interp",
                    "-dumpTrace",
                    format,
                    &name,
                    "Ring",
                ])
                .output()
                .unwrap();
            assert_eq!(out.status.code(), Some(12), "{out:?}");
            let text = String::from_utf8(out.stdout).unwrap();
            assert!(
                text.contains("3 states generated, 3 distinct states found")
                    && text.contains("State 3:")
                    && text.contains("x = 2"),
                "{text}"
            );
            if denied {
                assert!(
                    text.contains(&format!("postcondition {post}"))
                        || text.contains(&format!("Postcondition {post}")),
                    "{text}"
                );
                assert!(
                    text.contains(if format == "json" {
                        "Trace.json (Permission denied)"
                    } else {
                        "is false."
                    }),
                    "{text}"
                );
                let r = run(
                    check(&dir).args(["--cpu-backend", "interp", flag, &name]),
                    1,
                );
                assert_eq!(r["error"]["reason"], "fault", "{r}");
                assert!(r["stats"].is_null());
                assert_eq!(fs::read(&path).unwrap(), b"before");
            } else {
                assert!(text.contains("CounterExample written:"), "{text}");
                let bytes = fs::read(&path).unwrap();
                if format == "json" {
                    let trace: Value = serde_json::from_slice(&bytes).unwrap();
                    assert_eq!(trace["counterexample"]["state"][2], json!([3,{"x":2}]));
                } else {
                    assert!(
                        String::from_utf8(bytes)
                            .unwrap()
                            .contains("CounterExample ==")
                    );
                }
            }
        }
    }
}

#[test]
fn compile_deadline_falls_back_to_running_probe_and_forced_jit_ignores_it() {
    let dir = tempfile::tempdir().unwrap();
    let cache = dir.path().join("cache");
    // 20,001 states keep the tier-0 probe running past 1 ms while the 250-way disjunction keeps
    // compilation running past 1 ms so the compile ceiling fires deterministically
    fs::write(
        dir.path().join("SlowCompile.tla"),
        r#"---- MODULE SlowCompile ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == (x < 20000 /\ x' = x + 1) \/ (\E k \in 1..250 : x = 50000 + k /\ x' = k)
====
"#,
    )
    .unwrap();
    fs::write(
        dir.path().join("SlowCompile.cfg"),
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    )
    .unwrap();

    let auto = run(
        Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .current_dir(dir.path())
            .args(["check", "SlowCompile.tla", "--json", "--cache-dir"])
            .arg(&cache)
            .env("WARPSPEC_NO_GPU", "1")
            .env("WARPSPEC_COMPILE_MAX_MS", "1")
            .env_remove("WARPSPEC_CPU_BACKEND")
            .env_remove("WARPSPEC_TIER0")
            .env_remove("WARPSPEC_TIER0_RACE")
            .env_remove("WARPSPEC_TIER0_MAX_STATES")
            .env_remove("WARPSPEC_TIER0_MAX_MS"),
        0,
    );
    assert_eq!(auto["result"], "ok", "{auto}");
    assert_eq!(auto["cpu_backend"], "interp", "{auto}");
    assert_eq!(auto["stats"]["distinct"], 20_001, "{auto}");
    assert_eq!(auto["stats"]["generated"], 20_001, "{auto}");
    assert_eq!(auto["stats"]["depth"], 20_001, "{auto}");
    assert!(auto["error"].is_null(), "{auto}");
    assert!(
        auto["tier0"]["outcome"] == "fallback" || auto["tier0"]["outcome"] == "checked",
        "{auto}"
    );
    if auto["tier0"]["outcome"] == "fallback" {
        assert_eq!(auto["tier0"]["compile_deadline"], "fallback", "{auto}");
    }

    // hitting the ceiling must never cache a decline, and unset WARPSPEC_COMPILE_MAX_MS defaults
    // to unbounded compilation
    let compiled = run(
        Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .current_dir(dir.path())
            .args(["check", "SlowCompile.tla", "--cpu", "--json", "--cache-dir"])
            .arg(&cache)
            .env("WARPSPEC_TIER0", "off")
            .env_remove("WARPSPEC_COMPILE_MAX_MS")
            .env_remove("WARPSPEC_CPU_BACKEND"),
        0,
    );
    assert_eq!(compiled["cpu_backend"], "jit", "{compiled}");
    assert_eq!(compiled["stats"]["distinct"], 20_001, "{compiled}");

    // forced --cpu-backend jit ignores WARPSPEC_COMPILE_MAX_MS=1
    let forced_jit = run(
        Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .current_dir(dir.path())
            .args([
                "check",
                "SlowCompile.tla",
                "--cpu",
                "--cpu-backend",
                "jit",
                "--no-cache",
                "--json",
            ])
            .env("WARPSPEC_COMPILE_MAX_MS", "1"),
        0,
    );
    assert_eq!(forced_jit["cpu_backend"], "jit", "{forced_jit}");
    assert_eq!(forced_jit["stats"]["distinct"], 20_001, "{forced_jit}");
    assert!(forced_jit["error"].is_null(), "{forced_jit}");
}

#[test]
fn automatic_mode_probes_gpu_before_compiling_while_forced_gpu_reports_spec_blockers() {
    let dir = tempfile::tempdir().unwrap();
    fs::write(
        dir.path().join("GpuBlocked.tla"),
        r#"---- MODULE GpuBlocked ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x < 2 /\ PrintT(x) /\ x' = x + 1
====
"#,
    )
    .unwrap();
    fs::write(
        dir.path().join("GpuBlocked.cfg"),
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    )
    .unwrap();

    // automatic mode checks probe_device first so WARPSPEC_NO_GPU skips GPU compilation
    let auto = run(
        Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .current_dir(dir.path())
            .args(["check", "GpuBlocked.tla", "--json"])
            .env("WARPSPEC_NO_GPU", "1")
            .env_remove("WARPSPEC_CPU_BACKEND")
            .env_remove("WARPSPEC_CUDA_BACKEND"),
        0,
    );
    assert_eq!(auto["backend"], "cpu", "{auto}");
    assert_eq!(auto["gpu_ineligible"]["outcome"], "cpu_fallback", "{auto}");
    assert_eq!(
        auto["gpu_ineligible"]["blockers"][0]["kind"], "device",
        "{auto}"
    );
    assert_eq!(
        auto["gpu_ineligible"]["blockers"][0]["subject"]["name"], "WARPSPEC_NO_GPU",
        "{auto}"
    );

    // forced --gpu still compiles first so spec-level refusal reasons stay informative
    let forced = run(
        Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .current_dir(dir.path())
            .args(["check", "GpuBlocked.tla", "--gpu", "--json"])
            .env("WARPSPEC_NO_GPU", "1")
            .env_remove("WARPSPEC_CPU_BACKEND")
            .env_remove("WARPSPEC_CUDA_BACKEND"),
        1,
    );
    assert_eq!(forced["result"], "stopped", "{forced}");
    assert_eq!(forced["gpu_ineligible"]["outcome"], "refused", "{forced}");
    assert_eq!(
        forced["gpu_ineligible"]["blockers"][0]["kind"], "cpu_only_builtin",
        "{forced}"
    );
}

#[test]
fn default_mode_tier0_race_does_not_leak_effects_on_printing_spec() {
    let dir = tempfile::tempdir().unwrap();
    fs::write(
        dir.path().join("PrintStart.tla"),
        r#"---- MODULE PrintStart ----
EXTENDS Naturals, TLC
VARIABLE x
ASSUME PrintT("hello")
Init == x = 0
Next == x < 3 /\ x' = x + 1
====
"#,
    )
    .unwrap();
    fs::write(
        dir.path().join("PrintStart.cfg"),
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    )
    .unwrap();

    let r = run(
        Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .current_dir(dir.path())
            .args(["check", "PrintStart.tla", "--no-cache", "--json"])
            .env("WARPSPEC_NO_GPU", "1")
            .env_remove("WARPSPEC_CPU_BACKEND")
            .env_remove("WARPSPEC_TIER0")
            .env_remove("WARPSPEC_TIER0_RACE")
            .env_remove("WARPSPEC_TIER0_MAX_STATES")
            .env_remove("WARPSPEC_TIER0_MAX_MS"),
        0,
    );
    assert_eq!(r["result"], "ok", "{r}");
    assert_eq!(r["cpu_backend"], "jit", "{r}");
    assert!(r["speculative"].is_null(), "{r}");
    assert_eq!(r["prints"], json!(["\"hello\""]), "{r}");
    assert_eq!(r["stats"]["distinct"], 4, "{r}");
}

#[test]
fn compile_deadline_retries_compiled_when_probe_stops_out_of_reach() {
    let dir = tempfile::tempdir().unwrap();
    let cache = dir.path().join("cache");
    // 40,001 states with a 300-way disjunction ensure the 35,000-state probe spends well over
    // several hundred milliseconds before hitting OutOfReach while compilation polls past the
    // 1 ms deadline in milliseconds, eliminating any race between probe completion and deadline
    fs::write(
        dir.path().join("DeadlineRetry.tla"),
        r#"---- MODULE DeadlineRetry ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == (x < 40000 /\ x' = x + 1) \/ (\E k \in 1..300 : x = 500000 + k /\ x' = k)
====
"#,
    )
    .unwrap();
    fs::write(
        dir.path().join("DeadlineRetry.cfg"),
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    )
    .unwrap();

    // 35,000-state probe limit keeps the probe running well past 1 ms so Halt::Deadline fires;
    // when the probe then stops OutOfReach, the check retries CPU compilation with no deadline
    // and completes compiled on JIT without caching a decline or reporting unsupported
    let r = run(
        Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .current_dir(dir.path())
            .args(["check", "DeadlineRetry.tla", "--json", "--cache-dir"])
            .arg(&cache)
            .env("WARPSPEC_NO_GPU", "1")
            .env("WARPSPEC_COMPILE_MAX_MS", "1")
            .env("WARPSPEC_TIER0_MAX_STATES", "35000")
            .env("WARPSPEC_TIER0_MAX_MS", "60000")
            .env_remove("WARPSPEC_CPU_BACKEND")
            .env_remove("WARPSPEC_TIER0")
            .env_remove("WARPSPEC_TIER0_RACE"),
        0,
    );
    assert_eq!(r["result"], "ok", "{r}");
    assert_eq!(r["cpu_backend"], "jit", "{r}");
    assert_eq!(r["stats"]["distinct"], 40_001, "{r}");
    assert_eq!(r["stats"]["generated"], 40_001, "{r}");
    assert_eq!(r["tier0"]["outcome"], "promoted", "{r}");
    assert_eq!(r["tier0"]["compile_deadline"], "retry", "{r}");
    assert!(r["error"].is_null(), "{r}");
}

#[test]
fn compile_deadline_falls_back_to_interpreter_when_probe_has_effects() {
    let dir = tempfile::tempdir().unwrap();
    // PrintT runs only at x = 15,000 so startup has no effects, the probe stays running past
    // the 1 ms compile deadline (triggering Halt::Deadline), and then stops with HadEffects so
    // wait_after_deadline falls back to the live interpreter and prints once
    fs::write(
        dir.path().join("DeadlineEffects.tla"),
        r#"---- MODULE DeadlineEffects ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next ==
    \/ (\E k \in 1..300 : x = 500000 + k /\ x' = k)
    \/ (x < 20000 /\ (IF x = 15000 THEN PrintT("mid") ELSE TRUE) /\ x' = x + 1)
====
"#,
    )
    .unwrap();
    fs::write(
        dir.path().join("DeadlineEffects.cfg"),
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    )
    .unwrap();

    let r = run(
        Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .current_dir(dir.path())
            .args(["check", "DeadlineEffects.tla", "--no-cache", "--json"])
            .env("WARPSPEC_NO_GPU", "1")
            .env("WARPSPEC_COMPILE_MAX_MS", "1")
            .env("WARPSPEC_TIER0_MAX_STATES", "30000")
            .env("WARPSPEC_TIER0_MAX_MS", "60000")
            .env_remove("WARPSPEC_CPU_BACKEND")
            .env_remove("WARPSPEC_TIER0")
            .env_remove("WARPSPEC_TIER0_RACE"),
        0,
    );
    assert_eq!(r["result"], "ok", "{r}");
    assert_eq!(r["cpu_backend"], "interp", "{r}");
    assert_eq!(r["stats"]["distinct"], 20_001, "{r}");
    assert_eq!(r["prints"], json!(["\"mid\""]), "{r}");
    assert!(r["error"].is_null(), "{r}");
    assert_eq!(r["tier0"]["outcome"], "fallback", "{r}");
    assert_eq!(r["tier0"]["compile_deadline"], "fallback", "{r}");
    assert_eq!(r["tier0"]["fallback_kind"], "limit", "{r}");
}

#[cfg(unix)]
#[test]
fn gen_accepts_stdin_cfg_while_check_declines_caching_non_regular_cfg() {
    use std::{io::Write, process::Stdio};

    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    fs::write(
        root.join("M.tla"),
        "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 3\n====\n",
    )
    .unwrap();
    let cfg_text = "INIT Init\nNEXT Next\n";
    let out_rs = root.join("out/M.rs");

    // warpspec gen with /dev/stdin cfg piped on stdin must succeed
    let mut gen_cmd = Command::new(env!("CARGO_BIN_EXE_warpspec"))
        .current_dir(root)
        .args(["gen", "M.tla", "/dev/stdin"])
        .arg(&out_rs)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    gen_cmd
        .stdin
        .take()
        .unwrap()
        .write_all(cfg_text.as_bytes())
        .unwrap();
    let gen_out = gen_cmd.wait_with_output().unwrap();
    assert!(
        gen_out.status.success(),
        "gen /dev/stdin failed: {}",
        String::from_utf8_lossy(&gen_out.stderr)
    );
    assert!(out_rs.is_file());

    // warpspec check with /dev/stdin cfg piped on stdin must still succeed without draining
    // stdin before startup and without caching or starting a tier-0 probe
    let cache = root.join("cache");
    let mut chk = Command::new(env!("CARGO_BIN_EXE_warpspec"))
        .current_dir(root)
        .args([
            "check",
            "M.tla",
            "/dev/stdin",
            "--cpu",
            "--json",
            "--cache-dir",
        ])
        .arg(&cache)
        .env("WARPSPEC_NO_GPU", "1")
        .env_remove("WARPSPEC_TIER0")
        .env_remove("WARPSPEC_CPU_BACKEND")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    chk.stdin
        .take()
        .unwrap()
        .write_all(cfg_text.as_bytes())
        .unwrap();
    let chk_out = chk.wait_with_output().unwrap();
    assert_eq!(
        chk_out.status.code(),
        Some(0),
        "check /dev/stdin failed: {}",
        String::from_utf8_lossy(&chk_out.stderr)
    );
    let report: Value = serde_json::from_slice(&chk_out.stdout).unwrap();
    assert_eq!(report["stats"]["distinct"], 3, "{report}");
    assert!(
        report["cache"].is_null(),
        "non-regular cfg must not be cached: {report}"
    );
    assert!(
        report["speculative"].is_null(),
        "non-regular cfg must not start tier-0 probe: {report}"
    );
}

#[test]
fn compile_deadline_text_mode_lets_running_probe_finish_past_first_progress() {
    let dir = tempfile::tempdir().unwrap();
    fs::write(
        dir.path().join("TextDeadline.tla"),
        r#"---- MODULE TextDeadline ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == (x < 20000 /\ x' = x + 1) \/ (\E k \in 1..250 : x = 50000 + k /\ x' = k)
====
"#,
    )
    .unwrap();
    fs::write(
        dir.path().join("TextDeadline.cfg"),
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    )
    .unwrap();

    // normal text output (no --json) with a tiny progress interval (5 ms): hitting
    // WARPSPEC_COMPILE_MAX_MS=1 must let the already-running probe finish instead of cancelling
    // it at the first progress report and restarting interpret() from scratch
    let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
        .current_dir(dir.path())
        .args(["check", "TextDeadline.tla", "--no-cache"])
        .env("WARPSPEC_NO_GPU", "1")
        .env("WARPSPEC_COMPILE_MAX_MS", "1")
        .env("WARPSPEC_PROGRESS_INTERVAL", "0.005")
        .env_remove("WARPSPEC_CPU_BACKEND")
        .env_remove("WARPSPEC_TIER0")
        .env_remove("WARPSPEC_TIER0_RACE")
        .env_remove("WARPSPEC_TIER0_MAX_STATES")
        .env_remove("WARPSPEC_TIER0_MAX_MS")
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(
        out.status.code(),
        Some(0),
        "stdout:\n{stdout}\nstderr:\n{stderr}"
    );
    assert!(
        stdout.contains("No error has been found.")
            && stdout.contains("20001 states generated, 20001 distinct states found"),
        "stdout:\n{stdout}\nstderr:\n{stderr}"
    );
    assert!(
        !stderr.contains("[interpreter]"),
        "probe should finish without restarting the live interpreter:\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
}

#[test]
fn warm_cache_in_automatic_mode_skips_tier0_and_deadline_fallback() {
    let dir = tempfile::tempdir().unwrap();
    let cache = dir.path().join("cache");
    // VIEW + temporal PROPERTY is GPU-ineligible at compile time, yet compiles and caches on
    // CPU JIT; a 250-way disjunction keeps compilation above 1 ms so WARPSPEC_COMPILE_MAX_MS=1
    // would trip if tier 0 had not been given up before GPU/CPU compilation started
    fs::write(
        dir.path().join("WarmAuto.tla"),
        r#"---- MODULE WarmAuto ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == (x < 5 /\ x' = x + 1) \/ (\E k \in 1..250 : x = 50000 + k /\ x' = k)
Show == x
Live == <> (x = 5)
====
"#,
    )
    .unwrap();
    fs::write(
        dir.path().join("WarmAuto.cfg"),
        "INIT Init\nNEXT Next\nVIEW Show\nPROPERTY Live\nCHECK_DEADLOCK FALSE\n",
    )
    .unwrap();

    // warm the CPU JIT .wscode cache first (stuttering violates <> (x = 5), exit 13)
    let warmed = run(
        Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .current_dir(dir.path())
            .args([
                "check",
                "WarmAuto.tla",
                "--cpu",
                "--cpu-backend",
                "jit",
                "--json",
                "--cache-dir",
            ])
            .arg(&cache)
            .env_remove("WARPSPEC_COMPILE_MAX_MS"),
        13,
    );
    assert_eq!(warmed["result"], "violation", "{warmed}");
    assert_eq!(warmed["violation"]["property"], "Live", "{warmed}");
    assert_eq!(warmed["cpu_backend"], "jit", "{warmed}");
    assert_eq!(warmed["cache"]["hit"], false, "{warmed}");

    // automatic mode with a warm CPU image must give up tier 0 before GPU or CPU compilation,
    // so neither an already-finished probe nor WARPSPEC_COMPILE_MAX_MS=1 degrades to interp
    for no_gpu in [true, false] {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_warpspec"));
        cmd.current_dir(dir.path())
            .args(["check", "WarmAuto.tla", "--json", "--cache-dir"])
            .arg(&cache)
            .env("WARPSPEC_COMPILE_MAX_MS", "1")
            .env("WARPSPEC_TIER0_MAX_MS", "60000")
            .env_remove("WARPSPEC_CPU_BACKEND")
            .env_remove("WARPSPEC_CUDA_BACKEND")
            .env_remove("WARPSPEC_TIER0")
            .env_remove("WARPSPEC_TIER0_RACE")
            .env_remove("WARPSPEC_TIER0_MAX_STATES");
        if no_gpu {
            cmd.env("WARPSPEC_NO_GPU", "1");
        } else {
            cmd.env_remove("WARPSPEC_NO_GPU");
        }
        let r = run(&mut cmd, 13);
        assert_eq!(r["result"], "violation", "no_gpu={no_gpu}: {r}");
        assert_eq!(r["violation"]["property"], "Live", "no_gpu={no_gpu}: {r}");
        assert_eq!(r["backend"], "cpu", "no_gpu={no_gpu}: {r}");
        assert_eq!(r["cpu_backend"], "jit", "no_gpu={no_gpu}: {r}");
        assert_eq!(r["cache"]["hit"], true, "no_gpu={no_gpu}: {r}");
        assert!(r["speculative"].is_null(), "no_gpu={no_gpu}: {r}");
    }
}

#[test]
fn restored_option_conflicts_limits_and_dfid() {
    let dir = model();
    for flag in ["--checkpoint", "--recover"] {
        for other in [&["--continue"][..], &["--dfid", "5"], &["--gpu"]] {
            let mut args = vec![flag, "d"];
            args.extend_from_slice(other);
            let r = run(check(&dir).args(&args), 1);
            assert_eq!(r["result"], "stopped", "{args:?}: {r}");
            assert_eq!(r["error"]["kind"], "usage", "{args:?}: {r}");
        }
    }
    let ck_dir = dir.path().join("ck");
    let ck = run(
        check(&dir).args(["--checkpoint", ck_dir.to_str().unwrap(), "--cpu"]),
        0,
    );
    assert_eq!(ck["result"], "ok", "{ck}");
    assert_eq!(ck["stats"]["generated"], 4, "{ck}");
    assert_eq!(ck["stats"]["distinct"], 3, "{ck}");

    for other in [
        &["--slots", "64"][..],
        &["--spill", "s"],
        &["--frontier", "64"],
        &["--trace-limit", "64"],
        &["--dfid", "3"],
        &["--checkpoint", "c"],
        &["--recover", "c"],
    ] {
        let mut args = vec!["--simulate"];
        args.extend_from_slice(other);
        let r = run(check(&dir).args(&args), 1);
        assert_eq!(r["result"], "stopped", "{args:?}: {r}");
        assert_eq!(r["error"]["kind"], "usage", "{args:?}: {r}");
    }
    for other in [
        &["--dfid", "3"][..],
        &["--checkpoint", "c"],
        &["--recover", "c"],
        &["--coverage"],
        &["--dump-dot", "g.dot"],
        &["--dump-states", "s.dump"],
    ] {
        let mut args = vec!["--generate"];
        args.extend_from_slice(other);
        let r = run(check(&dir).args(&args), 1);
        assert_eq!(r["result"], "stopped", "{args:?}: {r}");
        assert_eq!(r["error"]["kind"], "usage", "{args:?}: {r}");
    }
    for bad in ["4294967297", "2^61", "2^63", "9223372036854775809"] {
        let r = run(check(&dir).args(["--slots", bad]), 1);
        assert_eq!(r["result"], "stopped", "{bad}: {r}");
        assert_eq!(r["error"]["kind"], "usage", "{bad}: {r}");
        let msg = r["error"]["message"].as_str().unwrap_or_default();
        assert!(msg.contains("at most 2^32 slots"), "{bad}: {msg}");
    }
    let jit_env = run(
        check(&dir)
            .arg("--cpu")
            .env("WARPSPEC_CPU_BACKEND", " JIT "),
        0,
    );
    assert_eq!(jit_env["cpu_backend"], "jit", "{jit_env}");
    assert_eq!(jit_env["stats"]["distinct"], 3, "{jit_env}");
    assert_eq!(jit_env["stats"]["generated"], 4, "{jit_env}");
    for (variable, flag) in [
        ("Interp", None),
        ("tier0", None),
        ("jit", Some("interp")),
        ("bad", Some("interp")),
    ] {
        let mut command = check(&dir);
        command.arg("--cpu").env("WARPSPEC_CPU_BACKEND", variable);
        if let Some(flag) = flag {
            command.args(["--cpu-backend", flag]);
        }
        let r = run(&mut command, 0);
        assert_eq!(r["cpu_backend"], "interp", "{variable} {flag:?}: {r}");
        assert_eq!(r["stats"]["distinct"], 3, "{variable} {flag:?}: {r}");
    }
    let bad_env = run(check(&dir).arg("--cpu").env("WARPSPEC_CPU_BACKEND", "c"), 1);
    assert_eq!(bad_env["result"], "stopped", "{bad_env}");
    assert_eq!(bad_env["error"]["kind"], "usage", "{bad_env}");
    let msg = bad_env["error"]["message"].as_str().unwrap_or_default();
    assert!(
        msg.contains("WARPSPEC_CPU_BACKEND") && msg.contains("expected auto, jit or interp"),
        "{msg}"
    );

    let spec = dir.path().join("Ring.tla");
    let cfg = dir.path().join("Ring.cfg");
    let (spec_s, cfg_s) = (spec.to_str().unwrap(), cfg.to_str().unwrap());
    for backend in [harness::AUTO_COLD, "interp", "jit"] {
        for threads in ["4", "3"] {
            let out = harness::run(&[
                "check",
                spec_s,
                cfg_s,
                "--cpu",
                "--cpu-backend",
                backend,
                "--simulate",
                "--num-traces",
                "10",
                "--depth",
                "4",
                "--seed",
                "5",
                "--threads",
                threads,
                "--json",
            ]);
            let r = harness::json(&out);
            assert_eq!(out.status.code(), Some(0), "{backend} t={threads}: {r}");
            assert_eq!(r["mode"], "simulate", "{backend} t={threads}: {r}");
            assert_eq!(
                r["threads"],
                threads.parse::<u64>().unwrap(),
                "{backend} t={threads}: {r}"
            );
            assert_eq!(r["simulation"]["traces"], 10, "{backend} t={threads}: {r}");
            assert_eq!(
                r["simulation"]["traces_completed"], 10,
                "{backend} t={threads}: {r}"
            );
            assert_eq!(r["simulation"]["depth"], 4, "{backend} t={threads}: {r}");
            assert_eq!(r["simulation"]["seed"], 5, "{backend} t={threads}: {r}");
            assert_eq!(
                r["simulation"]["states_generated"], 41,
                "{backend} t={threads}: {r}"
            );
            if backend == "jit" {
                assert_eq!(r["cpu_backend"], "jit", "{r}");
            }
        }
        let out = harness::run(&[
            "check",
            spec_s,
            cfg_s,
            "--cpu",
            "--cpu-backend",
            backend,
            "--generate",
            "--num-traces",
            "8",
            "--depth",
            "12",
            "--seed",
            "7",
            "--aril",
            "3",
            "--json",
        ]);
        let r = harness::json(&out);
        assert_eq!(out.status.code(), Some(0), "{backend}: {r}");
        assert_eq!(r["mode"], "simulate", "{backend}: {r}");
        assert_eq!(r["simulation"]["traces"], 8, "{backend}: {r}");
        assert_eq!(r["simulation"]["traces_completed"], 8, "{backend}: {r}");
        assert_eq!(r["simulation"]["depth"], 12, "{backend}: {r}");
        assert_eq!(r["simulation"]["seed"], 7, "{backend}: {r}");
        assert_eq!(r["simulation"]["states_generated"], 97, "{backend}: {r}");
        if backend == "jit" {
            assert_eq!(r["cpu_backend"], "jit", "{r}");
        }
    }

    let dfid_dir = tempfile::tempdir().unwrap();
    let dfid_spec = dfid_dir.path().join("DfidFlags.tla");
    let pass_cfg = dfid_dir.path().join("Pass.cfg");
    let fail_cfg = dfid_dir.path().join("Fail.cfg");
    fs::write(
        &dfid_spec,
        "---- MODULE DfidFlags ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x < 3 /\\ x' = x + 1\nInv == x < 5\nInvBad == x < 2\nLive == <>(x = 4)\n====\n",
    )
    .unwrap();
    fs::write(
        &pass_cfg,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nPROPERTY Live\n",
    )
    .unwrap();
    fs::write(
        &fail_cfg,
        "INIT Init\nNEXT Next\nINVARIANT InvBad\nPROPERTY Live\n",
    )
    .unwrap();
    for backend in [harness::AUTO_COLD, "interp", "jit"] {
        let out = harness::run(&[
            "check",
            dfid_spec.to_str().unwrap(),
            pass_cfg.to_str().unwrap(),
            "--cpu",
            "--cpu-backend",
            backend,
            "--dfid",
            "5",
            "--threads",
            "8",
            "--skip-liveness",
            "--no-deadlock",
            "--no-trace",
            "--json",
        ]);
        let r = harness::json(&out);
        assert_eq!(out.status.code(), Some(0), "{backend}: {r}");
        assert_eq!(r["mode"], "dfid", "{backend}: {r}");
        assert_eq!(r["threads"], 1, "{backend}: {r}");
        assert_eq!(r["stats"]["generated"], 10, "{backend}: {r}");
        assert_eq!(r["stats"]["distinct"], 4, "{backend}: {r}");
        assert_eq!(r["stats"]["depth"], 4, "{backend}: {r}");
        assert_eq!(r["stats"]["dfid"]["max_depth"], 5, "{backend}: {r}");
        assert_eq!(r["stats"]["dfid"]["complete"], true, "{backend}: {r}");
        assert_eq!(r["stats"]["dfid"]["deadlock"], false, "{backend}: {r}");
        assert!(r["trace"].is_null(), "{backend}: {r}");
        if backend == "jit" {
            assert_eq!(r["cpu_backend"], "jit", "{r}");
        }

        let out = harness::run(&[
            "check",
            dfid_spec.to_str().unwrap(),
            fail_cfg.to_str().unwrap(),
            "--cpu",
            "--cpu-backend",
            backend,
            "--dfid",
            "5",
            "--threads",
            "8",
            "--skip-liveness",
            "--no-deadlock",
            "--no-trace",
            "--json",
        ]);
        let r = harness::json(&out);
        assert_eq!(out.status.code(), Some(12), "{backend}: {r}");
        assert_eq!(r["mode"], "dfid", "{backend}: {r}");
        assert_eq!(r["threads"], 1, "{backend}: {r}");
        assert_eq!(r["violation"]["property"], "InvBad", "{backend}: {r}");
        assert_eq!(r["stats"]["generated"], 4, "{backend}: {r}");
        assert_eq!(r["stats"]["distinct"], 3, "{backend}: {r}");
        assert_eq!(r["stats"]["depth"], 3, "{backend}: {r}");
        assert_eq!(r["stats"]["dfid"]["max_depth"], 5, "{backend}: {r}");
        assert_eq!(r["stats"]["dfid"]["complete"], false, "{backend}: {r}");
        assert_eq!(r["stats"]["dfid"]["deadlock"], false, "{backend}: {r}");
        assert!(r["trace"].is_null(), "{backend}: {r}");
        if backend == "jit" {
            assert_eq!(r["cpu_backend"], "jit", "{r}");
        }
    }
}
