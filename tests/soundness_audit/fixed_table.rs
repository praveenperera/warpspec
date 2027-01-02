//! A search finishes the level that passes `--slots`, so a failure there is TLC's, and stops
//! with no answer where the level has none.
//! The bound applies to the whole search, to a level with `--compact`, and to one
//! parent's successors with both `--compact` and `--spill`

use serde_json::{Value, json};

use crate::gen_error_class::EVERY_BACKEND;
use crate::support::{
    BACKENDS, Expect, Tlc, arg, assert_every_run, assert_report, check, check_fixture_with,
    stopped_counts, write_spec,
};

fn assert_full(at: &str, code: Option<i32>, v: &Value) {
    assert_eq!(code, Some(1), "{at}: {v}");
    assert_eq!(v["result"], "stopped", "{at}: {v}");
    assert_eq!(v["error"]["kind"], "capacity", "{at}: {v}");
    for field in [
        "stats",
        "stopped_bfs",
        "compiled_bfs",
        "violation",
        "trace",
        "runner",
    ] {
        assert!(v[field].is_null(), "{at}: {field}: {v}");
    }
}

#[test]
fn slots_fill_on_every_backend_alike() {
    let climb: Vec<_> = (0..=5).map(|x| json!({ "x": x })).collect();
    let fails = Tlc::Violated("Inv", &climb);
    assert_every_run("SlotsFull", &["--slots", "5"], &Expect::everywhere(fails));
    for backend in EVERY_BACKEND {
        let run = |slots| {
            check_fixture_with(
                "SlotsFull",
                &["--cpu-backend", backend, "--slots", slots].map(String::from),
            )
        };
        // x = 5 has no slot, but TLC counts it and stops on Inv
        let (code, v) = run("5");
        let v = assert_report(backend, code, v, &fails);
        assert_eq!(stopped_counts(&v), (6, 6, 6), "{backend}: {v}");
        // x = 3 passes Inv, so the search stops at the end of its level
        let (code, v) = run("3");
        assert_full(backend, code, &v);
    }
    assert_every_run("SlotsFull", &["--slots", "6"], &Expect::everywhere(fails));
    // each level needs just one slot with a compact set
    let want = Expect {
        compact: fails,
        ..Expect::everywhere(Tlc::Stopped("capacity"))
    };
    assert_every_run("SlotsFull", &["--slots", "3"], &want);
}

/// The last successor is past the slots. TLC counts it as distinct, but never enqueues it. A
/// continued violation cannot complete an incomplete search
#[test]
fn the_last_successor_is_checked_before_the_search_stops() {
    let dir = tempfile::tempdir().unwrap();
    let spill = dir.path().join("spill");
    let (tla, cfg) = write_spec(
        dir.path(),
        "Level",
        "---- MODULE Level ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x = 0 /\\ x' \\in 1..3\nInv == x # 3\n====\n",
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    );
    let trace = [json!({"x":0}), json!({"x":3})];
    for backend in BACKENDS {
        for storage in [
            &["--slots", "3"][..],
            &["--compact", "16", "--slots", "2"],
            &[
                "--compact",
                "16",
                "--slots",
                "2",
                "--spill",
                arg(&spill),
                "--spill-ram",
                "0",
            ],
        ] {
            let at = format!("{backend} {storage:?}");
            let mut flags: Vec<_> = storage.iter().copied().map(String::from).collect();
            let (code, v) = check(&tla, &cfg, backend, &flags);
            let v = assert_report(&at, code, v, &Tlc::Violated("Inv", &trace));
            assert_eq!(stopped_counts(&v), (4, 4, 2), "{at}: {v}");
            flags.push("--continue".into());
            let (code, v) = check(&tla, &cfg, backend, &flags);
            assert_full(&at, code, &v);
        }
    }
}

/// Init checks every state before the search reports a slot shortage
#[test]
fn the_initial_state_beyond_the_limit_can_fail() {
    let dir = tempfile::tempdir().unwrap();
    let (tla, cfg) = write_spec(
        dir.path(),
        "InitialSlots",
        "---- MODULE InitialSlots ----\nEXTENDS Naturals\nVARIABLE x\nInit == x \\in 1..3\nNext == UNCHANGED x\nInv == x # 3\n====\n",
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    );
    for backend in EVERY_BACKEND {
        let (code, v) = check(&tla, &cfg, backend, &["--slots".into(), "2".into()]);
        assert_report(backend, code, v, &Tlc::Violated("Inv", &[json!({"x":3})]));
    }
}

/// Checks a model under `reduction` whose level past `slots` holds Inv's failure: Inv fails as
/// in TLC, and with no Inv to fail the level's end stops the check
fn check_reduced(
    name: &str,
    body: &str,
    reduction: &str,
    storage: &[&str],
    slots: u64,
    trace: &[Value],
    counts: Option<(u64, u64, u64)>,
) {
    let dir = tempfile::tempdir().unwrap();
    let source = format!("---- MODULE {name} ----\n{body}\n====\n");
    let conf = format!("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n{reduction}\n");
    let (tla, free) = write_spec(dir.path(), name, &source, &conf);
    let cfg = dir.path().join("Inv.cfg");
    std::fs::write(&cfg, format!("{conf}INVARIANT Inv\n")).unwrap();
    for backend in EVERY_BACKEND {
        let at = format!("{name} {backend} {storage:?}");
        let mut flags: Vec<_> = storage.iter().copied().map(String::from).collect();
        flags.extend(["--slots".into(), slots.to_string()]);
        let (code, v) = check(&tla, &cfg, backend, &flags);
        if backend == "interp" && !storage.is_empty() {
            assert_compact_refused(&at, code, v);
            continue;
        }
        let v = assert_report(&at, code, v, &Tlc::Violated("Inv", trace));
        if let Some(counts) = counts {
            assert_eq!(stopped_counts(&v), counts, "{at}: {v}");
        }
        let (code, v) = check(&tla, &free, backend, &flags);
        assert_full(&at, code, &v);
    }
}

fn assert_compact_refused(at: &str, code: Option<i32>, v: Value) {
    let v = assert_report(at, code, v, &Tlc::Refused);
    assert_eq!(v["result"], "stopped", "{at}: {v}");
    assert_eq!(v["error"]["kind"], "runner", "{at}: {v}");
    assert!(
        v["stats"].is_null() && v["trace"].is_null() && v["violation"].is_null(),
        "{at}: {v}"
    );
}

#[test]
fn a_level_past_the_slots_is_checked_under_a_view() {
    let model =
        |steps: &str| format!("EXTENDS Naturals\nVARIABLE x\n{steps}\nView == x\nInv == x # 3");
    check_reduced(
        "ViewInit",
        &model("Init == x \\in 1..3\nNext == UNCHANGED x"),
        "VIEW View",
        &[],
        2,
        &[json!({"x": 3})],
        None,
    );
    check_reduced(
        "ViewLevel",
        &model("Init == x = 0\nNext == x = 0 /\\ x' \\in 1..3"),
        "VIEW View",
        &[],
        3,
        &[json!({"x": 0}), json!({"x": 3})],
        Some((4, 4, 2)),
    );
    let trace: Vec<_> = (0..=5).map(|x| json!({"x": x})).collect();
    check_reduced(
        "ViewSlotsFull",
        "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x < 9 /\\ x' = x + 1\nView == x\nInv == x < 5",
        "VIEW View",
        &[],
        5,
        &trace,
        Some((6, 6, 6)),
    );
}

#[test]
fn a_level_past_the_slots_is_checked_under_symmetry() {
    let model = |steps: &str| {
        format!(
            "EXTENDS Naturals, TLC\nCONSTANTS a, b\nVARIABLES x, y\n{steps}\nSym == Permutations({{a, b}})\nInv == y # 3"
        )
    };
    let cfg = "CONSTANTS a = a b = b\nSYMMETRY Sym";
    let state = |y| json!({"x": "a", "y": y});
    for (storage, slots) in [(&[][..], 3), (&["--compact", "16"], 2)] {
        check_reduced(
            "SymInit",
            &model("Init == x = a /\\ y \\in 1..3\nNext == UNCHANGED <<x, y>>"),
            cfg,
            storage,
            2,
            &[state(3)],
            None,
        );
        check_reduced(
            "SymLevel",
            &model("Init == x = a /\\ y = 0\nNext == y = 0 /\\ x' = a /\\ y' \\in 1..3"),
            cfg,
            storage,
            slots,
            &[state(0), state(3)],
            Some((4, 4, 2)),
        );
    }
}

#[test]
fn continued_replay_does_not_apply_a_level_limit_to_the_whole_graph() {
    let dir = tempfile::tempdir().unwrap();
    let (tla, cfg) = write_spec(
        dir.path(),
        "ContinueCompactSlots",
        "---- MODULE ContinueCompactSlots ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x < 3 /\\ x' = x + 1\nInv == x # 3\n====\n",
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    );
    let trace: Vec<_> = (0..=3).map(|x| json!({"x": x})).collect();
    for backend in EVERY_BACKEND {
        let flags = ["--continue", "--compact", "16", "--slots", "2"].map(String::from);
        let (code, v) = check(&tla, &cfg, backend, &flags);
        if backend == "interp" {
            assert_compact_refused(backend, code, v);
            continue;
        }
        let v = assert_report(backend, code, v, &Tlc::Violated("Inv", &trace));
        assert_eq!(stopped_counts(&v), (4, 4, 4), "{backend}: {v}");
        let events = v["violations"].as_array().unwrap();
        assert_eq!(events.len(), 1, "{backend}: {v}");
        assert_eq!(events[0]["name"], "Inv", "{backend}: {v}");
        assert_eq!(events[0]["states"], 1, "{backend}: {v}");
        assert_eq!(events[0]["trace"], v["trace"], "{backend}: {v}");
    }
}

#[test]
fn overlapping_rows_fail_as_in_tlc_past_the_slots() {
    let dir = tempfile::tempdir().unwrap();
    let spill = dir.path().join("spill");
    for (name, width, parent, bad, generated, distinct, row_slots) in [
        ("Split", 284, 40, 14250, 5316, 4536, 330),
        ("Single", 1, 1, 10350, 353, 353, 350),
    ] {
        let (tla, cfg) = write_spec(
            dir.path(),
            name,
            &format!(
                r"---- MODULE {name} ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == \/ x = 0 /\ x' \in 1..{width}
        \/ x \in 1..{width} /\ \E k \in 0..(IF x = {parent} THEN 399 ELSE 119) : x' = 10000 + (x-1)*100 + k
Inv == x < {bad}
====
"
            ),
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        );
        let trace = [json!({"x":0}), json!({"x":parent}), json!({"x":bad})];
        for (slots, storage) in [
            (distinct - 1, &[][..]),
            (distinct - width - 2, &["--compact", "1024"]),
            (
                row_slots,
                &[
                    "--compact",
                    "1024",
                    "--spill",
                    arg(&spill),
                    "--spill-ram",
                    "0",
                ],
            ),
        ] {
            for threads in ["1", "4"] {
                for limit in ["2", "3"] {
                    let mut flags = [
                        "--threads",
                        threads,
                        "--trace-limit",
                        limit,
                        "--slots",
                        &slots.to_string(),
                    ]
                    .map(String::from)
                    .to_vec();
                    flags.extend(storage.iter().copied().map(String::from));
                    let (code, v) = check(&tla, &cfg, "jit", &flags);
                    let at = format!("{name} {flags:?}");
                    assert_eq!(code, Some(12), "{at}: {v}");
                    assert_eq!(v["result"], "violation", "{at}: {v}");
                    assert_eq!(v["violation"]["property"], "Inv", "{at}: {v}");
                    assert_eq!(stopped_counts(&v), (distinct, generated, 3), "{at}: {v}");
                    if threads == "1" || width == 1 {
                        assert_eq!(v["workers_ran"], 1, "{at}: {v}");
                        assert_eq!(v["parallel_batches"], 0, "{at}: {v}");
                    }
                    if limit == "3" {
                        assert_report(&at, code, v, &Tlc::Violated("Inv", &trace));
                    } else {
                        assert!(v["trace"].is_null(), "{at}: {v}");
                    }
                }
            }
        }
    }
}
