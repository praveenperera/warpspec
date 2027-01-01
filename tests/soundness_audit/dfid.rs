//! Each depth of a `--dfid` search kept the registers the one before it set, so a state could
//! read a register no step of its own depth had written. TLC's `DFIDModelChecker` creates its
//! workers anew at every depth, and a worker owns its numbered and named registers, so each
//! depth starts with none set. Only the call-stack replay of an error, which runs before the
//! next depth creates its workers, reads what the failing depth left

use serde_json::{Value, json};

use crate::harness::{json, run};
use crate::support::{BACKENDS, arg, write_spec};

/// The exit code and report of a check of `name` to `depth` on `backend`
fn check(
    dir: &std::path::Path,
    (name, body, cfg): (&str, &str, &str),
    depth: &str,
    backend: &str,
) -> (Option<i32>, Value) {
    let (tla, cfg) = write_spec(
        dir,
        name,
        &format!("---- MODULE {name} ----\nEXTENDS Naturals, TLC, TLCExt\n{body}\n====\n"),
        &format!("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n{cfg}\n"),
    );
    let out = run(&[
        "check",
        arg(&tla),
        arg(&cfg),
        "--cpu",
        "--cpu-backend",
        backend,
        "--dfid",
        depth,
        "--json",
    ]);
    (out.status.code(), json(&out))
}

/// Whether the run is of a forced compiled backend, which runs no depth-first search with
/// effects and must stop with no part of an answer
fn declined(at: &str, backend: &str, code: Option<i32>, v: &Value) -> bool {
    if !crate::evaluation_order::forces_compiled(backend) {
        return false;
    }
    assert_eq!(code, Some(1), "{at}: {v}");
    assert_eq!(v["result"], "stopped", "{at}: {v}");
    assert_eq!(v["error"]["reason"], "unsupported", "{at}: {v}");
    assert_eq!(v["prints"], json!([]), "{at}: {v}");
    for answer in ["stats", "stopped_bfs", "compiled_bfs", "violation", "trace"] {
        assert!(v[answer].is_null(), "{answer} at {at}: {v}");
    }
    true
}

/// TLC (2026.11.28) passes each with these generated and distinct counts, and prints these lines
#[test]
fn each_depth_starts_with_no_register_set() {
    let numbered = r"VARIABLES x, r
Init == x = 0 /\ r = 0
Next == x < 5 /\ x' = x + 1 /\ r' = TLCGetOrDefault(1, 0) /\ TLCSet(1, 7)
Inv == ~(x = 1 /\ r = 7)";
    // a depth-first search runs no POSTCONDITION, so nothing reads the last depth's registers
    let named = r#"VARIABLES x, r
Init == x = 0 /\ r = 0
Next == x < 5 /\ x' = x + 1 /\ r' = TLCGetOrDefault("s:n", 0) /\ TLCSet("s:n", 7)
Inv == ~(x = 1 /\ r = 7)
Post == PrintT(<<"post", x, TLCGetOrDefault("s:n", 0)>>)"#;
    // a depth counts at most three steps, where one count over the whole search passes three
    let budget = r"VARIABLE x
Init == x = 0
Next == x < 4 /\ TLCGetAndSet(1, +, 1, 0) < 3 /\ x' = x + 1";
    // past the last new state, so the final depth finds none and still starts afresh
    let cycle = r#"VARIABLE x
Init == x = 0
Next == /\ x' = (x + 1) % 3
        /\ PrintT(<<x, TLCGetOrDefault(1, 0)>>)
        /\ TLCSet(1, TLCGetOrDefault(1, 0) + 1)"#;
    let dir = tempfile::tempdir().expect("temp dir");
    for (case, depth, counts, prints) in [
        (
            ("Numbered", numbered, "INVARIANT Inv"),
            "4",
            (7, 4),
            json!([]),
        ),
        (
            ("Named", named, "INVARIANT Inv\nPOSTCONDITION Post"),
            "4",
            (7, 4),
            json!([]),
        ),
        (("Budget", budget, ""), "4", (7, 4), json!([])),
        (("Budget", budget, ""), "5", (10, 4), json!([])),
        (
            ("Cycle", cycle, ""),
            "7",
            (7, 3),
            json!([
                "<<0, 0>>", "<<0, 0>>", "<<1, 1>>", "<<0, 0>>", "<<1, 1>>", "<<2, 2>>"
            ]),
        ),
    ] {
        for b in BACKENDS.into_iter().chain(["interp"]) {
            let at = format!("{} to {depth} on {b}", case.0);
            let (code, v) = check(dir.path(), case, depth, b);
            if declined(&at, b, code, &v) {
                continue;
            }
            assert_eq!(code, Some(0), "{at}: {v}");
            assert_eq!(v["result"], "ok", "{at}: {v}");
            let s = &v["stats"];
            assert_eq!(
                (s["generated"].as_u64(), s["distinct"].as_u64()),
                (Some(counts.0), Some(counts.1)),
                "{at}: {v}"
            );
            assert_eq!(v["prints"], prints, "{at}: {v}");
        }
    }
}

/// TLC (2026.11.28) replays x = 1 on the failing depth's registers, 2 and 20: exit 76 with
/// 5 generated and 3 distinct
#[test]
fn a_replay_reads_the_registers_of_the_failing_depth() {
    let body = r#"VARIABLE x
Init == x = 0
Next == /\ x < 3
        /\ PrintT(<<x, TLCGetOrDefault(1, 0), TLCGetOrDefault("s:a", 0)>>)
        /\ TLCSet(1, TLCGetOrDefault(1, 0) + 1)
        /\ TLCSet("s:a", TLCGetOrDefault("s:a", 0) + 10)
        /\ x' = x + 1
Inv == x = 2 => 1 \div 0 = 1"#;
    let dir = tempfile::tempdir().expect("temp dir");
    for b in BACKENDS.into_iter().chain(["interp"]) {
        let (code, v) = check(dir.path(), ("Replay", body, "INVARIANT Inv"), "4", b);
        if declined(b, b, code, &v) {
            continue;
        }
        assert_eq!(code, Some(76), "{b}: {v}");
        assert_eq!(v["error"]["invariant"], "Inv", "{b}: {v}");
        assert_eq!(
            (&v["stats"]["generated"], &v["stats"]["distinct"]),
            (&json!(5), &json!(3)),
            "{b}: {v}"
        );
        let trace = v["trace"].as_array().expect("a trace");
        let xs: Vec<_> = trace.iter().map(|s| &s["vars"]["x"]).collect();
        assert_eq!(xs, [0, 1, 2], "{b}: {v}");
        assert_eq!(
            v["prints"],
            json!(["<<0, 0, 0>>", "<<0, 0, 0>>", "<<1, 1, 10>>", "<<1, 2, 20>>"]),
            "{b}: {v}"
        );
    }
}

#[test]
fn each_parent_checks_pruned_successors_before_moving_to_another_root() {
    let dir = tempfile::tempdir().unwrap();
    for (init, deadlocked) in [("0..2", false), ("2..4", true)] {
        let (tla, cfg) = write_spec(
            dir.path(),
            "CompetingRoots",
            &format!(
                r"---- MODULE CompetingRoots ----
EXTENDS Integers
VARIABLES x, y
Init == x \in {init} /\ y = 0
Next == x # 2 /\ UNCHANGED x /\ y' = -1
TypeOK == y = 0
====
"
            ),
            "INIT Init\nNEXT Next\nCONSTRAINT TypeOK\nINVARIANT TypeOK\nCHECK_DEADLOCK TRUE\n",
        );
        for backend in BACKENDS.into_iter().chain(["interp"]) {
            let (code, v) = crate::support::check(
                &tla,
                &cfg,
                backend,
                &["--dfid".into(), "4".into(), "--tlc-ints".into()],
            );
            let states: Vec<_> = v["trace"]
                .as_array()
                .unwrap()
                .iter()
                .map(|s| &s["vars"])
                .collect();
            assert_eq!(v["stats"]["distinct"], 3, "{backend}: {v}");
            if deadlocked {
                assert_eq!(code, Some(11), "{backend}: {v}");
                assert_eq!(v["result"], "deadlock", "{v}");
                assert_eq!(v["stats"]["generated"], 3, "{v}");
                assert_eq!(states, [&json!({"x":2, "y":0})]);
            } else {
                assert_eq!(code, Some(12), "{backend}: {v}");
                assert_eq!(v["violation"]["property"], "TypeOK", "{v}");
                assert_eq!(v["stats"]["generated"], 4, "{v}");
                assert_eq!(states, [&json!({"x":0, "y":0}), &json!({"x":0, "y":-1})]);
                assert_eq!(v["trace"][1]["pruned"], true, "{v}");
            }
        }
    }
}
