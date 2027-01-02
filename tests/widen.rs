//! A proven size is laid out before the search. A value past a guessed one starts the search again
//! with more room, and the report shows the last search alone

#[path = "support/harness.rs"]
mod harness;

use harness::{AUTO_COLD, counts, json, run, stdout};
use serde_json::{Value, json as value};
use std::path::{Path, PathBuf};

/// The check of a spec whose first layout holds every value
fn check(name: &str, backend: &str, extra: &[&str], exit: i32) -> Value {
    let v = may_widen(name, backend, extra, exit);
    assert!(v["auto_widen"].is_null(), "{v}");
    v
}

fn may_widen(name: &str, backend: &str, extra: &[&str], exit: i32) -> Value {
    let dir = if name == "TraceWideSeq" {
        "specs/regress"
    } else {
        "tests/specs"
    };
    let spec = format!("{dir}/{name}.tla");
    let mut args = vec!["check", &spec, "--cpu", "--json", "--cpu-backend", backend];
    args.extend_from_slice(extra);
    let out = run(&args);
    let v = json(&out);
    assert_eq!(out.status.code(), Some(exit), "{args:?}: {v}");
    assert_eq!(v["exit_code"], exit);
    if matches!(backend, "jit" | "rustc") && exit != 1 {
        assert_eq!(v["cpu_backend"], backend);
    }
    v
}

fn trace_of(v: &Value, var: &str) -> Vec<Value> {
    v["trace"]
        .as_array()
        .unwrap()
        .iter()
        .map(|s| s["vars"][var].clone())
        .collect()
}

fn lengths(v: &Value, var: &str) -> Vec<usize> {
    trace_of(v, var)
        .iter()
        .map(|x| x.as_array().unwrap().len())
        .collect()
}

#[test]
fn a_proved_width_is_selected_before_search() {
    for backend in crate::harness::active_backends(&[AUTO_COLD, "jit", "rustc", "interp"]) {
        let v = check("WidenCount", backend, &["--int-bits", "1"], 0);
        assert_eq!(counts(&v), (101, 101, 101));
        assert!(v["error"].is_null() && v["trace"].is_null());
    }
    for flags in [
        &["--no-auto-widen", "--int-bits", "7"][..],
        &["--no-auto-widen", "--tlc-ints"],
    ] {
        let v = check("WidenCount", "jit", flags, 0);
        assert_eq!(counts(&v), (101, 101, 101));
        assert!(v["trace"].is_null() && v["error"].is_null());
    }
}

/// A capacity limits open bounds alone: a proven one keeps its room, and TLC's answer stands,
/// whichever limits are selected and whether the engine or the storage was asked for
#[test]
fn a_proven_bound_keeps_its_room_under_every_selected_limit() {
    let limits: [&[&str]; 5] = [
        &[],
        &["--int-bits", "5"],
        &["--int-bits", "1", "--seq-words", "1", "--set-cap", "1"],
        &["--compact", "262144"],
        &["--compact", "262144", "--int-bits", "5"],
    ];
    for limit in limits {
        let flags = [limit, &["--no-auto-widen"]].concat();
        let compiled = limit.contains(&"--compact");
        for backend in ["auto", AUTO_COLD, "jit"] {
            for (name, exit, totals) in [
                ("ProvenRoom", 0, (101, 102, 101)),
                ("WidenCount", 0, (101, 101, 101)),
                ("EncodingOverflow", 0, (41, 41, 41)),
                ("PrunedTruncatedWide", 0, (1, 2, 1)),
                ("DropAppendFull", 11, (3, 4, 2)),
            ] {
                let v = check(name, backend, &flags, exit);
                let at = format!("{name} {backend} {flags:?}: {v}");
                assert_eq!(counts(&v), totals, "{at}");
                assert!(v["violation"].is_null() && v["error"].is_null(), "{at}");
                if compiled {
                    assert_eq!(v["cpu_backend"], "jit", "{at}");
                }
            }
        }
    }
    // the same room with the interpreter's probe off, so the compiled search must answer
    let out = harness::warpspec(&[
        "check",
        "tests/specs/ProvenRoom.tla",
        "--cpu",
        "--json",
        "--no-auto-widen",
        "--int-bits",
        "5",
    ])
    .env("WARPSPEC_TIER0", "off")
    .output()
    .unwrap();
    let v = json(&out);
    assert_eq!(out.status.code(), Some(0), "{v}");
    assert_eq!(v["cpu_backend"], "jit", "{v}");
    assert_eq!(counts(&v), (101, 102, 101), "{v}");
}

/// Each kind of open bound has the room of its own flag and of no other. A value past it stops
/// a compiled search without an answer, and the default check still gives TLC's
#[test]
fn an_open_bound_has_the_room_of_its_own_flag() {
    let schema: Value = serde_json::from_str(include_str!("../docs/schema/check-v1.json")).unwrap();
    let validator = jsonschema::draft202012::new(&schema).unwrap();
    for (name, exit, totals, short, others, enough) in [
        (
            "OpenIntLimit",
            12,
            (51, 51, 51),
            ["--int-bits", "5"],
            ["--seq-words", "2", "--set-cap", "20"],
            ["--int-bits", "6"],
        ),
        (
            "OpenSeqLimit",
            12,
            (41, 41, 41),
            ["--seq-words", "1"],
            ["--int-bits", "32", "--set-cap", "20"],
            ["--seq-words", "2"],
        ),
        (
            "SparseOverflow",
            0,
            (131_072, 131_072, 18),
            ["--set-cap", "16"],
            ["--int-bits", "32", "--seq-words", "2"],
            ["--set-cap", "17"],
        ),
    ] {
        for lock in [&[][..], &["--no-auto-widen"]] {
            for flags in [&short[..], &[&short[..], &others].concat()] {
                let flags = [flags, lock].concat();
                let v = check(name, "jit", &flags, 1);
                let at = format!("{name} {flags:?}: {v}");
                validator.validate(&v).unwrap();
                assert_eq!(v["result"], "stopped", "{at}");
                assert_eq!(v["error"]["kind"], "encoding_overflow", "{at}");
                assert_eq!(v["prints"], serde_json::json!([]), "{at}");
                for field in [
                    "stats",
                    "stopped_bfs",
                    "compiled_bfs",
                    "violation",
                    "violations",
                    "trace",
                    "lasso_trace",
                    "simulation",
                    "tier0",
                ] {
                    assert!(v[field].is_null(), "{field}: {at}");
                }
            }
            for (backend, flag) in [("jit", enough), (AUTO_COLD, short), ("auto", short)] {
                let flags = [&flag[..], lock].concat();
                let v = check(name, backend, &flags, exit);
                let at = format!("{name} {backend} {flags:?}: {v}");
                assert_eq!(counts(&v), totals, "{at}");
                if exit == 12 {
                    assert_eq!(v["violation"]["property"], "Inv", "{at}");
                    let trace = v["trace"].as_array().unwrap();
                    assert_eq!(trace.len(), totals.2 as usize, "{at}");
                }
            }
        }
    }
}

#[test]
fn the_first_violation_in_tlc_order_wins() {
    for (name, totals, property, trace) in [
        ("WidenPast", (6, 7, 3), "Inv", &[0, 1, 2][..]),
        ("WidenSameLevel", (3, 3, 2), "Inv", &[0, 1]),
        ("WidenFirstInCfg", (2, 2, 2), "A", &[0, 100]),
        ("WidenAfterViolation", (2, 2, 2), "B", &[0, 1]),
        ("WidenDfidAfter", (2, 2, 2), "Inv", &[0, 1]),
    ] {
        for backend in crate::harness::active_backends(&["jit", "rustc", "interp", AUTO_COLD]) {
            let v = check(name, backend, &["--int-bits", "1"], 12);
            assert_eq!(counts(&v), totals);
            assert_eq!(v["violation"]["property"], property);
            assert_eq!(trace_of(&v, "x"), trace);
            assert_eq!(v["trace"][1]["action"], "Next");
        }
    }
    let v = check("WidenPast", "jit", &["--no-trace"], 12);
    assert_eq!(counts(&v), (6, 7, 3));
    assert_eq!(v["violation"]["property"], "Inv");
    assert!(v["trace"].is_null());
}

#[test]
fn intermediate_sequences_and_pruned_successors_keep_every_element() {
    for backend in crate::harness::active_backends(&["jit", "rustc", "interp", AUTO_COLD]) {
        let narrow = ["--seq-words", "1", "--int-bits", "1"];
        let v = check("AutoDropsStep", backend, &narrow, 11);
        assert_eq!(counts(&v), (3, 3, 3));
        assert_eq!(lengths(&v, "s"), [12, 12, 11]);
        assert_eq!(trace_of(&v, "x"), [0, 40, 40]);
        assert_eq!(v["trace"][2]["action"], "Step");

        let v = check("DropAppendFull", backend, &narrow, 11);
        assert_eq!(counts(&v), (3, 4, 2));
        assert_eq!(lengths(&v, "s"), [28, 28]);
        assert_eq!(trace_of(&v, "x"), [0, 29]);
        assert_eq!(v["trace"][1]["action"], "Grow");

        let v = check("ConcatToOther", backend, &narrow, 11);
        assert_eq!(counts(&v), (3, 4, 2));
        assert_eq!(lengths(&v, "t"), [0, 26]);
        assert_eq!(v["trace"][1]["action"], "Grow");

        let v = check("CapRoomDropsBound", backend, &["--seq-cap-room"], 12);
        assert_eq!(counts(&v), (2, 3, 1));
        assert_eq!(v["violation"]["property"], "Safe");
        assert_eq!(lengths(&v, "s"), [25, 26]);
        assert_eq!(v["trace"][1]["vars"]["s"][25], 6);
        assert_eq!(v["trace"][1]["pruned"], true);
    }
}

/// The bound on another sequence still sizes it where no flag asks for more room
#[test]
fn cap_room_keeps_the_bounds_after_the_cap_it_widens() {
    for backend in crate::harness::active_backends(&[AUTO_COLD, "jit", "rustc", "interp"]) {
        // TLC: Safe fails on Grow's pruned successor, s with 26 elements, while t's Len <= 30
        // still sizes t for Init's 27 elements
        let v = check("CapRoomDropsBound", backend, &[], 12);
        assert_eq!(v["violation"]["property"], "Safe", "{backend}: {v}");
        assert_eq!(lengths(&v, "s"), [25, 26], "{backend}: {v}");
    }
}

/// A successor past the usual width and one that breaks Inv share a level, on one thread or many
#[test]
fn a_violation_beside_a_wide_successor_is_reported_on_any_thread_count() {
    for backend in crate::harness::active_backends(&[AUTO_COLD, "jit", "rustc", "interp"]) {
        for threads in ["1", "8"] {
            let v = check("WidenSameLevel", backend, &["--threads", threads], 12);
            assert_eq!(
                v["violation"]["property"], "Inv",
                "{backend}, {threads}: {v}"
            );
            assert_eq!(trace_of(&v, "x"), [0, 1], "{backend}, {threads}: {v}");
        }
    }
}

/// A record is looked up in a set that holds another shape too, whatever its sequence's length
#[test]
fn a_record_is_found_among_records_of_two_shapes() {
    for backend in [AUTO_COLD, "interp", "jit"] {
        // only a compiled search keeps a compact table
        let ways = if backend == "interp" { 1 } else { 2 };
        for flags in &[&[][..], &["--compact", "65536"]][..ways] {
            let v = check("TwoShapes", backend, flags, 0);
            assert_eq!(counts(&v), (4, 4, 4), "{backend} {flags:?}");
            let v = check("TwoShapesClash", backend, flags, 76);
            assert_eq!(counts(&v), (2, 2, 2), "{backend} {flags:?}");
            assert_eq!(v["error"]["invariant"], "Clash", "{v}");
            assert_eq!(trace_of(&v, "n"), [0, 1]);
        }
    }
}

/// Infinite domains and identity-sensitive values require the interpreter
#[test]
fn wide_and_mixed_values_keep_tlc_counts() {
    for (name, totals) in [
        ("UnionRecordsBesideBitset", (28, 81, 5)),
        ("UnionLiteralBesideBitset", (8, 8, 3)),
        ("UnionGuardedBesideBitset", (28, 65, 7)),
        ("ListedSeqOps", (1802, 3213, 13)),
        ("ListedSubSeqEdgeCases", (10, 44, 4)),
        ("WidenBudget", (12341, 24341, 341)),
        ("IntShrinksSeq", (2, 3, 2)),
        ("WidenTooWide", (14, 14, 14)),
        ("TraceOption", (41, 41, 41)),
    ] {
        // TLC keeps the sets `log` is drawn from in forms the compilers do not tell apart
        let listed = name.starts_with("Listed");
        for backend in [AUTO_COLD, "interp", "jit"] {
            if listed && backend == "jit" {
                continue;
            }
            let v = check(
                name,
                backend,
                &["--seq-words", "1", "--int-bits", "1", "--set-cap", "1"],
                0,
            );
            assert_eq!(counts(&v), totals, "{name}");
            assert!(v["trace"].is_null() && v["error"].is_null());
        }
    }
}

#[test]
fn sequence_errors_are_not_encoding_overflows() {
    for backend in [AUTO_COLD, "interp"] {
        for (name, exit, totals) in [
            ("UnionRecordsBadField", 75, (1, 1, 1)),
            ("ListedSubSeqError", 255, (6, 7, 3)),
            ("ListedSubSeqAlwaysError", 255, (1, 1, 1)),
            ("CutDiv", 255, (1, 1, 1)),
            ("CutDivIndex", 255, (1, 1, 1)),
        ] {
            let v = check(name, backend, &[], exit);
            assert_eq!(counts(&v), totals);
            assert_eq!(v["error"]["kind"], "next_evaluation");
            match name {
                "UnionRecordsBadField" => assert_eq!(trace_of(&v, "step"), [0]),
                "ListedSubSeqError" => assert_eq!(trace_of(&v, "cut"), [0, 1]),
                "ListedSubSeqAlwaysError" => assert_eq!(lengths(&v, "log"), [0]),
                _ => assert_eq!(lengths(&v, "s"), [12]),
            }
        }
    }
}

#[test]
fn full_carriers_do_not_prune_a_violation() {
    for backend in [AUTO_COLD, "interp"] {
        let v = check("CutFirst", backend, &[], 12);
        assert_eq!(counts(&v), (1, 2, 1));
        assert_eq!(v["violation"]["property"], "Safe");
        assert_eq!(v["trace"][1]["action"], "Grow");
        assert_eq!(v["trace"][1]["pruned"], true);
        assert_eq!(lengths(&v, "s"), [12, 13]);
        // rebuilding the last step runs all of Next, whose later copies divide by zero, so TLC
        // reports Safe but its trace ends at the state before the step
        let v = check("FamilyCut", backend, &[], 12);
        assert_eq!(counts(&v), (1, 2, 1));
        assert_eq!(v["violation"]["property"], "Safe");
        assert_eq!(v["trace"][0]["action"], "Initial predicate");
        assert_eq!(lengths(&v, "s"), [12]);
        for name in ["CutIndex", "CutDynamicIndex"] {
            let v = check(name, backend, &[], 12);
            assert_eq!(counts(&v), (2, 2, 2));
            assert_eq!(v["violation"]["property"], "Inv");
            assert_eq!(trace_of(&v, "x"), [0, 1]);
        }
        for (name, n, len) in [
            ("SeqAppendTail", 13, 12),
            ("SeqConcatTail", 2, 18),
            ("SeqLimit", 2, 101),
        ] {
            let v = check(name, backend, &[], 12);
            assert_eq!(counts(&v), (n, n, n));
            assert_eq!(v["violation"]["property"], "Safe");
            assert_eq!(lengths(&v, "s"), vec![len; n as usize]);
            assert_eq!(v["trace"][n as usize - 1]["vars"]["s"][len - 1], 1023);
        }
        let v = check("TraceWideSeq", backend, &[], 12);
        assert_eq!(counts(&v), (35, 36, 4));
        assert_eq!(v["violation"]["property"], "Bad");
        assert_eq!(lengths(&v, "s"), [20, 20, 18, 16]);
    }
}

/// Cap prunes the seventh element and Other keeps it. Either way TLC finds Safe false, with no
/// room asked for past the proven six elements
#[test]
fn a_constrained_length_keeps_its_successor_with_or_without_cap_room() {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("Room.tla");
    std::fs::write(
        &spec,
        r"---- MODULE Room ----
EXTENDS Sequences, Naturals
VARIABLE s
Init == s = <<0,0,0,0,0,1023>>
Next == Len(s) = 6 /\ s' = Append(s, 1)
Cap == Len(s) <= 6
Other == TRUE
Safe == Len(s) = 6
====",
    )
    .unwrap();
    for (cap, room) in [
        ("Cap", true),
        ("Cap", false),
        ("Other", true),
        ("Other", false),
    ] {
        std::fs::write(
            dir.path().join("Room.cfg"),
            format!("INIT Init\nNEXT Next\nINVARIANT Safe\nCONSTRAINT {cap}\n"),
        )
        .unwrap();
        let mut args = vec![
            "check",
            spec.to_str().unwrap(),
            "--cpu",
            "--cpu-backend",
            "jit",
            "--json",
            "--seq-words",
            "1",
            "--no-auto-widen",
        ];
        if room {
            args.push("--seq-cap-room");
        }
        let out = run(&args);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(12), "{cap} {room}: {v}");
        let kept = u64::from(cap == "Other");
        assert_eq!(counts(&v), (1 + kept, 2, 1 + kept), "{cap} {room}: {v}");
        assert_eq!(v["violation"]["property"], "Safe");
        assert_eq!(lengths(&v, "s"), [6, 7]);
        assert_eq!(v["trace"][1]["pruned"] == true, cap == "Cap", "{v}");
    }
}

#[test]
fn forced_jit_keeps_widened_passing_counts() {
    struct PassCase<'a> {
        spec: &'a str,
        cfg: Option<&'a str>,
        extra: &'a [&'a str],
        totals: (u64, u64, u64),
    }
    let cases = [
        PassCase {
            spec: "tests/specs/UnionRecordsBesideBitset.tla",
            cfg: None,
            extra: &[],
            totals: (28, 81, 5),
        },
        PassCase {
            spec: "tests/specs/UnionLiteralBesideBitset.tla",
            cfg: None,
            extra: &[],
            totals: (8, 8, 3),
        },
        PassCase {
            spec: "tests/specs/IntShrinksSeq.tla",
            cfg: None,
            extra: &[],
            totals: (2, 3, 2),
        },
        PassCase {
            spec: "tests/specs/IntShrinksSeq.tla",
            cfg: None,
            extra: &["--seq-words", "4"],
            totals: (2, 3, 2),
        },
        PassCase {
            spec: "tests/specs/TraceOption.tla",
            cfg: None,
            extra: &[],
            totals: (41, 41, 41),
        },
        PassCase {
            spec: "tests/specs/TraceOption.tla",
            cfg: None,
            extra: &["--no-trace"],
            totals: (41, 41, 41),
        },
        PassCase {
            spec: "specs/regress/TraceWideSeq.tla",
            cfg: Some("specs/regress/TraceWideSeqAll.cfg"),
            extra: &[],
            totals: (2402, 2999, 6),
        },
    ];
    for case in cases {
        for backend in [AUTO_COLD, "interp", "jit"] {
            let mut args = vec!["check", case.spec];
            if let Some(cfg) = case.cfg {
                args.push(cfg);
            }
            args.extend_from_slice(&["--cpu", "--json", "--cpu-backend", backend]);
            args.extend_from_slice(case.extra);
            let out = run(&args);
            let v = json(&out);
            assert_eq!(out.status.code(), Some(0), "{args:?}: {v}");
            assert_eq!(v["exit_code"], 0, "{args:?}: {v}");
            assert_eq!(counts(&v), case.totals, "{args:?}: {v}");
            assert!(
                v["trace"].is_null() && v["error"].is_null(),
                "{args:?}: {v}"
            );
            if backend == "jit" {
                assert_eq!(v["cpu_backend"], "jit", "{args:?}: {v}");
            }
        }
    }
}

#[test]
fn forced_jit_keeps_widened_violations_and_errors() {
    for backend in [AUTO_COLD, "interp", "jit"] {
        let v = check("CutFirst", backend, &[], 12);
        assert_eq!(counts(&v), (1, 2, 1), "{backend}: {v}");
        assert_eq!(v["violation"]["property"], "Safe", "{backend}: {v}");
        assert_eq!(v["trace"][1]["action"], "Grow", "{backend}: {v}");
        assert_eq!(v["trace"][1]["pruned"], true, "{backend}: {v}");
        assert_eq!(lengths(&v, "s"), [12, 13], "{backend}: {v}");

        for name in ["CutIndex", "CutDynamicIndex"] {
            let v = check(name, backend, &[], 12);
            assert_eq!(counts(&v), (2, 2, 2), "{name} {backend}: {v}");
            assert_eq!(v["violation"]["property"], "Inv", "{name} {backend}: {v}");
            assert_eq!(trace_of(&v, "x"), [0, 1], "{name} {backend}: {v}");
        }

        let v = check("CutDiv", backend, &[], 255);
        assert_eq!(counts(&v), (1, 1, 1), "{backend}: {v}");
        assert_eq!(v["error"]["kind"], "next_evaluation", "{backend}: {v}");
        assert_eq!(lengths(&v, "s"), [12], "{backend}: {v}");

        let v = check("UnionRecordsBadField", backend, &[], 75);
        assert_eq!(counts(&v), (1, 1, 1), "{backend}: {v}");
        assert_eq!(v["error"]["kind"], "next_evaluation", "{backend}: {v}");
        assert_eq!(trace_of(&v, "step"), [0], "{backend}: {v}");

        let v = check("SeqAppendTail", backend, &[], 12);
        assert_eq!(counts(&v), (13, 13, 13), "{backend}: {v}");
        assert_eq!(v["violation"]["property"], "Safe", "{backend}: {v}");
        assert_eq!(lengths(&v, "s"), vec![12; 13], "{backend}: {v}");
        assert_eq!(
            trace_of(&v, "s")[12],
            Value::from(vec![1023; 12]),
            "{backend}: {v}"
        );

        let v = check("SeqConcatTail", backend, &[], 12);
        assert_eq!(counts(&v), (2, 2, 2), "{backend}: {v}");
        assert_eq!(v["violation"]["property"], "Safe", "{backend}: {v}");
        assert_eq!(lengths(&v, "s"), [18, 18], "{backend}: {v}");
        assert_eq!(v["trace"][1]["vars"]["s"][17], 1023, "{backend}: {v}");

        let v = check("TraceWideSeq", backend, &[], 12);
        assert_eq!(counts(&v), (35, 36, 4), "{backend}: {v}");
        assert_eq!(v["violation"]["property"], "Bad", "{backend}: {v}");
        assert_eq!(lengths(&v, "s"), [20, 20, 18, 16], "{backend}: {v}");

        let out = run(&[
            "check",
            "specs/regress/TraceWideSeq.tla",
            "--cpu",
            "--cpu-backend",
            backend,
        ]);
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(12), "{backend}: {text}");
        assert!(
            text.contains("Invariant Bad is violated"),
            "{backend}: {text}"
        );
        assert!(
            text.contains(
                "/\\ s = <<200, 250, 300, 350, 400, 450, 500, 550, 600, 650, 700, 750, 800, 850, 900, 950>>"
            ),
            "{backend}: {text}"
        );
    }
}

#[test]
fn dfid_and_continue_keep_widened_answers() {
    for backend in [AUTO_COLD, "interp", "jit"] {
        for (name, property, totals, xs) in [
            ("WidenFirstInCfg", "A", (2, 3, 2), [0, 100]),
            ("WidenSameLevel", "Inv", (3, 3, 2), [0, 1]),
            ("WidenDfidAfter", "Inv", (2, 2, 2), [0, 1]),
        ] {
            let v = check(name, backend, &["--dfid", "10"], 12);
            assert_eq!(counts(&v), totals, "{name} {backend}: {v}");
            assert_eq!(
                v["violation"]["property"], property,
                "{name} {backend}: {v}"
            );
            assert_eq!(trace_of(&v, "x"), xs, "{name} {backend}: {v}");
        }

        let v = check("WidenCount", backend, &["--dfid", "200"], 0);
        assert_eq!(counts(&v), (101, 5151, 101), "{backend}: {v}");
        assert!(
            v["error"].is_null() && v["trace"].is_null(),
            "{backend}: {v}"
        );

        for extra in [&["--continue"][..], &["--continue", "--int-bits", "10"]] {
            let v = check("WidenFirstInCfg", backend, extra, 12);
            assert_eq!(counts(&v), (5, 5, 3), "{backend} {extra:?}: {v}");
            let names: Vec<&str> = v["violations"]
                .as_array()
                .expect("violations")
                .iter()
                .filter_map(|f| f["name"].as_str())
                .collect();
            assert_eq!(names, ["A", "B"], "{backend} {extra:?}: {v}");
        }
    }
}

/// Its name, its module and cfg, and TLC's distinct states, generated states and depth
struct Grows {
    name: &'static str,
    body: &'static str,
    cfg: &'static str,
    counts: (u64, u64, u64),
}

const PLAIN: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

/// Specs with a value past the room its variable gets by default, each with TLC's answer
const GROWS: [Grows; 7] = [
    Grows {
        name: "Ind",
        body: r"VARIABLES s, n
Init == s = <<>> /\ n = 0
Next == n < 60 /\ n' = n + 1 /\ s' = s \o <<1, 2>>
Inv == Len(s) >= 0",
        cfg: PLAIN,
        counts: (61, 61, 61),
    },
    Grows {
        name: "IndInt",
        body: INT,
        cfg: PLAIN,
        counts: (29, 29, 29),
    },
    Grows {
        name: "Ninety",
        body: r"VARIABLES q, n
Init == q = <<>> /\ n = 0
Next == n < 90 /\ n' = n + 1 /\ q' = q \o <<n % 2, 0, 1>>
Inv == TRUE",
        cfg: PLAIN,
        counts: (91, 91, 91),
    },
    Grows {
        name: "Members",
        body: r"VARIABLES s, n
Init == s = {} /\ n = 0
Next == n < 40 /\ n' = n + 1 /\ s' = s \cup {n * 3}
Inv == TRUE",
        cfg: PLAIN,
        counts: (41, 41, 41),
    },
    Grows {
        name: "Inside",
        body: r"VARIABLES s, n
Init == s = [a |-> <<<<>>, {}>>] /\ n = 0
Next == n < 40 /\ n' = n + 1 /\ s' = [s EXCEPT !.a[1] = Append(@, n % 3)]
Inv == TRUE",
        cfg: PLAIN,
        counts: (41, 41, 41),
    },
    Grows {
        name: "Live",
        body: r"VARIABLES s, n
Init == s = <<>> /\ n = 0
Next == n < 30 /\ n' = n + 1 /\ s' = s \o <<1, 2, 3>>
Spec == Init /\ [][Next]_<<s, n>> /\ WF_<<s, n>>(Next)
Done == <>(Len(s) = 90)",
        cfg: "SPECIFICATION Spec\nPROPERTY Done\nCHECK_DEADLOCK FALSE\n",
        counts: (31, 31, 31),
    },
    Grows {
        name: "View",
        body: r"VARIABLES s, n
Init == s = <<>> /\ n = 0
Next == n < 30 /\ n' = n + 1 /\ s' = s \o <<1, 2, 3>>
V == <<Len(s), s>>",
        cfg: "INIT Init\nNEXT Next\nVIEW V\nCHECK_DEADLOCK FALSE\n",
        counts: (31, 31, 31),
    },
];

const INT: &str = r"VARIABLES s, n
Init == s = 1 /\ n = 0
Next == n < 28 /\ n' = n + 1 /\ s' = s * 2
Inv == s > 0";

fn write(dir: &Path, name: &str, body: &str, cfg: &str) -> PathBuf {
    let spec = dir.join(name).with_extension("tla");
    let text =
        format!("---- MODULE {name} ----\nEXTENDS Naturals, Sequences, TLC, CSV\n{body}\n====\n");
    std::fs::write(&spec, text).unwrap();
    std::fs::write(spec.with_extension("cfg"), cfg).unwrap();
    spec
}

/// The report of `spec` checked with `flags`, which the published schema must accept
fn report(spec: &Path, flags: &[&str], exit: i32) -> Value {
    let schema: Value = serde_json::from_str(include_str!("../docs/schema/check-v1.json")).unwrap();
    let mut args = vec!["check", spec.to_str().unwrap(), "--cpu", "--json"];
    args.extend_from_slice(flags);
    let out = run(&args);
    let v = json(&out);
    assert_eq!(out.status.code(), Some(exit), "{args:?}: {v}");
    (jsonschema::draft202012::new(&schema).unwrap())
        .validate(&v)
        .unwrap_or_else(|e| panic!("{args:?}: {e}: {v}"));
    v
}

/// The integer bits, sequence words, set members and cap room of every step, first to last
fn rooms(v: &Value) -> Vec<[Value; 4]> {
    let room = |r: &Value| {
        ["int_bits", "seq_words", "set_cap", "seq_cap_room"].map(|field| r[field].clone())
    };
    let steps = v["auto_widen"]["steps"].as_array().unwrap();
    let mut rooms: Vec<_> = steps.iter().map(|s| room(&s["from"])).collect();
    for (step, next) in steps.iter().zip(rooms.iter().skip(1)) {
        assert_eq!(room(&step["to"]), *next, "{v}");
    }
    rooms.push(room(&v["auto_widen"]["room"]));
    rooms
}

/// A value past its guess starts a wider search in every mode that takes the spec
fn widens_in_every_mode(name: &str) {
    let dir = tempfile::tempdir().unwrap();
    let g = GROWS.iter().find(|g| g.name == name).unwrap();
    let spec = write(dir.path(), g.name, g.body, g.cfg);
    let spill = dir.path().join("spill");
    let spill = ["--spill", spill.to_str().unwrap()];
    for mode in [
        &["--cpu-backend", "jit"][..],
        &["--cpu-backend", "jit", "--fp128"],
        &["--cpu-backend", "jit", "--continue"],
        &["--cpu-backend", "jit", "--compact", "16"],
        &[
            "--cpu-backend",
            "jit",
            "--compact",
            "16",
            spill[0],
            spill[1],
        ],
        &["--compact", "16"],
        &["--compact", "16", spill[0], spill[1]],
    ] {
        // a compact table takes no liveness and no VIEW, and a continued search no liveness
        let refused: &[&str] = match name {
            "Live" => &["--compact", "--continue"],
            "View" => &["--compact"],
            _ => &[],
        };
        if mode.iter().any(|flag| refused.contains(flag)) {
            continue;
        }
        let v = report(&spec, mode, 0);
        assert_eq!(counts(&v), g.counts, "{mode:?}: {v}");
        assert_eq!(v["cpu_backend"], "jit", "{mode:?}: {v}");
        assert!(rooms(&v).len() > 1, "{mode:?}: {v}");
        assert!(v["auto_widen"]["refused"].is_null(), "{v}");
        assert_eq!(v["compile"]["outcome"], "compiled", "{v}");
    }
}

#[test]
fn a_concatenation_widens_in_every_mode() {
    widens_in_every_mode("Ind");
}

#[test]
fn an_integer_widens_in_every_mode() {
    widens_in_every_mode("IndInt");
}

#[test]
fn a_sequence_of_ninety_steps_widens_in_every_mode() {
    widens_in_every_mode("Ninety");
}

#[test]
fn a_sparse_set_widens_in_every_mode() {
    widens_in_every_mode("Members");
}

#[test]
fn a_sequence_in_a_tuple_in_a_record_widens_in_every_mode() {
    widens_in_every_mode("Inside");
}

#[test]
fn a_temporal_property_widens_in_every_mode() {
    widens_in_every_mode("Live");
}

#[test]
fn a_view_widens_in_every_mode() {
    widens_in_every_mode("View");
}

/// A depth-first search visits each of the first n states once per bound
#[test]
fn a_depth_first_search_widens() {
    let dir = tempfile::tempdir().unwrap();
    for g in GROWS.iter().filter(|g| g.cfg == PLAIN) {
        let spec = write(dir.path(), g.name, g.body, g.cfg);
        let v = report(&spec, &["--cpu-backend", "jit", "--dfid", "200"], 0);
        let n = g.counts.0;
        assert_eq!(counts(&v), (n, n * (n + 1) / 2, n), "{}: {v}", g.name);
        assert!(rooms(&v).len() > 1, "{}: {v}", g.name);
    }
}

#[test]
fn each_step_names_its_cause_and_widens_nothing_else() {
    let dir = tempfile::tempdir().unwrap();
    let spec = write(dir.path(), "IndInt", INT, PLAIN);
    let v = report(&spec, &["--cpu-backend", "jit"], 0);
    let widths = [5, 10, 20, 32].map(|bits| [bits.into(), Value::Null, 16.into(), false.into()]);
    assert_eq!(rooms(&v), widths);
    for step in v["auto_widen"]["steps"].as_array().unwrap() {
        assert_eq!(step["cause"]["kind"], "int", "{v}");
        assert_eq!(step["cause"]["at"], "s", "{v}");
    }

    let body = r"VARIABLES s, n
Init == s = <<>> /\ n = 0
Next == n < 200 /\ n' = n + 1 /\ s' = Append(s, n % 2)
Inv == TRUE";
    let spec = write(dir.path(), "Long", body, PLAIN);
    let v = report(&spec, &["--cpu-backend", "jit", "--seq-words", "1"], 0);
    assert_eq!(counts(&v), (201, 201, 201));
    for room in rooms(&v) {
        assert_eq!((&room[0], &room[2]), (&value!(5), &value!(16)), "{v}");
    }
}

/// The violation is past the first layout, so only the wider search may count or show a state
#[test]
fn only_the_last_search_is_reported() {
    let dir = tempfile::tempdir().unwrap();
    let body = r#"VARIABLES s, n
ASSUME PrintT("begin") /\ CSVWrite("%1$s", <<1>>, "events.csv")
Init == s = <<>> /\ n = 0
Next == n < 60 /\ n' = n + 1 /\ s' = s \o <<1, 2>>
Inv == n < 55
Post == PrintT(TLCGet("distinct")) /\ CSVWrite("%1$s", <<2>>, "events.csv")"#;
    write(
        dir.path(),
        "Once",
        body,
        &format!("{PLAIN}POSTCONDITION Post\n"),
    );
    let events = dir.path().join("events.csv");
    // the log is beside the spec, where the check runs
    let check = |flags: &[&str]| {
        let _ = std::fs::remove_file(&events);
        let out = std::process::Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .current_dir(dir.path())
            .args(["check", "Once.tla", "--cpu", "--json"])
            .args(flags)
            .output()
            .unwrap();
        let v = json(&out);
        assert_eq!(out.status.code(), Some(12), "{v}");
        assert_eq!(std::fs::read_to_string(&events).unwrap(), "1\n2\n");
        v
    };
    let interp = check(&["--cpu-backend", "interp"]);
    for flags in [
        &["--cpu-backend", "jit"][..],
        &["--cpu-backend", "jit", "--compact", "16"],
        &["--compact", "16"],
    ] {
        let v = check(flags);
        assert!(rooms(&v).len() > 1, "{v}");
        assert_eq!(counts(&v), counts(&interp));
        for field in ["prints", "violation", "postcondition", "trace"] {
            assert_eq!(v[field], interp[field], "{field}: {v}");
        }
        assert_eq!(v["trace"].as_array().map(Vec::len), Some(56));
    }
}

/// What keeps the first layout says so, and stops with the typed cause
#[test]
fn a_check_that_may_not_widen_stops() {
    let dir = tempfile::tempdir().unwrap();
    let spec = write(dir.path(), "IndInt", INT, PLAIN);
    let saved = dir.path().join("saved");
    for flags in [
        &["--no-auto-widen", "--cpu-backend", "jit"][..],
        &["--no-auto-widen", "--cpu-backend", "jit", "--continue"],
        &["--no-auto-widen", "--cpu-backend", "jit", "--dfid", "40"],
        &["--no-auto-widen", "--compact", "16"],
        &["--checkpoint", saved.to_str().unwrap()],
    ] {
        let v = report(&spec, flags, 1);
        assert_eq!(v["result"], "stopped", "{v}");
        assert_eq!(v["error"]["kind"], "encoding_overflow", "{v}");
        assert_eq!(v["error"]["cause"]["kind"], "int", "{v}");
        assert_eq!(v["error"]["cause"]["at"], "s", "{v}");
        assert_eq!(v["auto_widen"]["steps"], value!([]), "{v}");
        assert!(v["auto_widen"]["refused"].is_string(), "{v}");
        assert!(v["stats"].is_null() && v["trace"].is_null(), "{v}");
    }
    // the interpreter needs no layout
    let v = report(&spec, &["--no-auto-widen"], 0);
    assert_eq!(counts(&v), (29, 29, 29));
    assert_eq!(v["cpu_backend"], "interp", "{v}");
}

#[test]
fn the_widest_layout_ends_in_the_typed_stop() {
    let dir = tempfile::tempdir().unwrap();
    // a 31-bit element leaves room for two in a word
    let body = r"VARIABLES s, n
Init == s = <<>> /\ n = 0
Next == n < 40 /\ n' = n + 1 /\ s' = Append(s, (n % 2) * 2147483647)
Inv == TRUE";
    let spec = write(dir.path(), "Endless", body, PLAIN);
    let v = report(&spec, &["--cpu-backend", "jit"], 1);
    assert_eq!(v["error"]["kind"], "encoding_overflow", "{v}");
    assert!(v["auto_widen"]["refused"].is_string(), "{v}");
    let words: Vec<_> = rooms(&v).into_iter().map(|r| r[1].clone()).collect();
    assert_eq!(words, [Value::Null, 4.into(), 8.into(), 16.into()]);
    let v = report(&spec, &[], 0);
    assert_eq!(counts(&v), (41, 41, 41));
    assert_eq!(v["cpu_backend"], "interp", "{v}");
}

#[test]
fn an_error_tlc_raises_starts_no_wider_search() {
    for (name, totals) in [("CutDiv", (1, 1, 1)), ("CutDivIndex", (1, 1, 1))] {
        let v = check(name, "jit", &[], 255);
        assert_eq!(counts(&v), totals);
        assert_eq!(v["error"]["kind"], "next_evaluation");
        assert_eq!(lengths(&v, "s"), [12]);
    }
}

/// The wider model is cached under its own key, and the next check finds it again
#[test]
fn a_cached_model_widens_as_a_new_one_does() {
    let dir = tempfile::tempdir().unwrap();
    let spec = write(dir.path(), "IndInt", INT, PLAIN);
    let cache = dir.path().join("cache");
    let flags = [
        "--cpu-backend",
        "jit",
        "--cache-dir",
        cache.to_str().unwrap(),
    ];
    let cold = report(&spec, &flags, 0);
    let warm = report(&spec, &flags, 0);
    assert_eq!(cold["cache"]["hit"], false, "{cold}");
    assert_eq!(warm["cache"]["hit"], true, "{warm}");
    for v in [&cold, &warm] {
        assert_eq!(counts(v), (29, 29, 29));
        assert_eq!(rooms(v).len(), 4, "{v}");
        assert_eq!(v["auto_widen"], cold["auto_widen"]);
    }
}

/// TLC's answers for the specs v0.4.0's JIT widened, on the JIT again
#[test]
fn specs_the_jit_once_widened_keep_tlcs_answers() {
    for (name, totals) in [
        ("UnionRecordsBesideBitset", (28, 81, 5)),
        ("UnionLiteralBesideBitset", (8, 8, 3)),
        ("WidenBudget", (12341, 24341, 341)),
        ("IntShrinksSeq", (2, 3, 2)),
        ("WidenTooWide", (14, 14, 14)),
        ("TraceOption", (41, 41, 41)),
    ] {
        for flags in [
            &[][..],
            &["--no-trace"],
            &["--int-bits", "1", "--seq-words", "1"],
        ] {
            let v = may_widen(name, "jit", flags, 0);
            assert_eq!(counts(&v), totals, "{name} {flags:?}: {v}");
            assert!(v["trace"].is_null() && v["error"].is_null());
        }
    }
    for (name, property, totals, var, lens) in [
        ("CutFirst", "Safe", (1, 2, 1), "s", &[12, 13][..]),
        ("FamilyCut", "Safe", (1, 2, 1), "s", &[12]),
        ("CapRoomDropsBound", "Safe", (2, 3, 1), "s", &[25, 26]),
        ("TraceWideSeq", "Bad", (35, 36, 4), "s", &[20, 20, 18, 16]),
    ] {
        let v = may_widen(name, "jit", &[], 12);
        assert_eq!(counts(&v), totals, "{name}: {v}");
        assert_eq!(v["violation"]["property"], property, "{name}: {v}");
        assert_eq!(lengths(&v, var), lens, "{name}: {v}");
    }
    for name in ["CutIndex", "CutDynamicIndex"] {
        let v = may_widen(name, "jit", &[], 12);
        assert_eq!(counts(&v), (2, 2, 2));
        assert_eq!(trace_of(&v, "x"), [0, 1]);
    }
    for (name, n, len) in [("SeqAppendTail", 13, 12), ("SeqConcatTail", 2, 18)] {
        let v = may_widen(name, "jit", &[], 12);
        assert_eq!(counts(&v), (n, n, n));
        assert_eq!(lengths(&v, "s"), vec![len; n as usize]);
    }
    let v = may_widen("UnionRecordsBadField", "jit", &[], 75);
    assert_eq!(counts(&v), (1, 1, 1));
    assert_eq!(v["error"]["kind"], "next_evaluation");
}

/// A depth-first search meets a violation before an overflow or after it
#[test]
fn a_depth_first_violation_stands_whatever_overflows_beside_it() {
    for (name, trace) in [
        ("WidenDfidAfter", &[0, 1][..]),
        ("WidenSameLevel", &[0, 1]),
        ("WidenFirstInCfg", &[0, 100]),
        ("WidenPast", &[0, 1, 2]),
    ] {
        let interp = may_widen(name, "interp", &["--dfid", "10"], 12);
        let v = may_widen(name, "jit", &["--dfid", "10", "--int-bits", "1"], 12);
        assert_eq!(counts(&v), counts(&interp), "{name}: {v}");
        assert_eq!(v["violation"], interp["violation"]);
        assert_eq!(trace_of(&v, "x"), trace, "{name}: {v}");
    }
}

/// Every violation TLC's -continue finds, with the values past the first layout
#[test]
fn a_continued_search_finds_violations_on_both_sides_of_an_overflow() {
    let flags = ["--continue", "--int-bits", "1"];
    let interp = may_widen("WidenFirstInCfg", "interp", &flags, 12);
    let v = may_widen("WidenFirstInCfg", "jit", &flags, 12);
    let names = |v: &Value| -> Vec<Value> {
        let found = v["violations"].as_array().unwrap();
        found.iter().map(|f| f["name"].clone()).collect()
    };
    assert_eq!(names(&v), ["A", "B"], "{v}");
    assert_eq!(names(&v), names(&interp));
    assert_eq!(counts(&v), counts(&interp));
}

/// In the last level one successor outgrows a layout that held the levels before it, and another
/// breaks an invariant
fn same_level(dir: &Path, name: &str, order: [&str; 2], invariants: &str) -> PathBuf {
    let [first, second] = order;
    let body = format!(
        r"VARIABLES x, n
Init == x = 1 /\ n = 0
Next == /\ n < 9 /\ n' = n + 1
        /\ IF n < 8 THEN x' = x * 3 ELSE x' = {first} \/ x' = {second}
Far == x /= 2624400
Near == x /= 2"
    );
    let cfg = format!("INIT Init\nNEXT Next\nINVARIANTS {invariants}\nCHECK_DEADLOCK FALSE\n");
    write(dir, name, &body, &cfg)
}

/// A value past the layout may break an invariant TLC reports before the one the first search
/// found in that level
#[test]
fn an_overflow_beside_a_violation_is_settled_by_the_wider_search() {
    let dir = tempfile::tempdir().unwrap();
    let (far, near) = ("x * 400", "x - 6559");
    for (name, order, invariants, totals, property, steps) in [
        ("FarFirst", [far, near], "Near Far", (10, 10, 10), "Far", 3),
        ("FarOnly", [far, near], "Near", (11, 11, 10), "Near", 3),
        ("FarLast", [near, far], "Far", (11, 11, 10), "Far", 3),
        // TLC stops before it computes the value that does not fit
        (
            "NearFirst",
            [near, far],
            "Far Near",
            (10, 10, 10),
            "Near",
            2,
        ),
    ] {
        let spec = same_level(dir.path(), name, order, invariants);
        let spill = dir.path().join(name);
        let spill = ["--compact", "16", "--spill", spill.to_str().unwrap()];
        for flags in [
            &["--threads", "1"][..],
            &["--threads", "8"],
            &["--compact", "16"],
            &spill,
        ] {
            let flags = [&["--cpu-backend", "jit"], flags].concat();
            let v = report(&spec, &flags, 12);
            assert_eq!(counts(&v), totals, "{name} {flags:?}: {v}");
            assert_eq!(
                v["violation"]["property"], property,
                "{name} {flags:?}: {v}"
            );
            assert_eq!(v["trace"].as_array().unwrap().len(), 10, "{v}");
            assert_eq!(rooms(&v).len(), steps + 1, "{name} {flags:?}: {v}");
        }
        let fixed = [
            "--cpu-backend",
            "jit",
            "--int-bits",
            "20",
            "--no-auto-widen",
        ];
        let v = report(&spec, &fixed, if steps == 3 { 1 } else { 12 });
        if steps == 3 {
            assert_eq!(v["error"]["kind"], "encoding_overflow", "{v}");
            assert!(v["trace"].is_null() && v["violation"].is_null(), "{v}");
        }
    }
    // -continue goes on past each violation, to the same states in any order
    for (name, order) in [("Both", [far, near]), ("BothSwapped", [near, far])] {
        let spec = same_level(dir.path(), name, order, "Far Near");
        let v = report(&spec, &["--cpu-backend", "jit", "--continue"], 12);
        assert_eq!(counts(&v), (11, 11, 10), "{v}");
        let mut found: Vec<_> = (v["violations"].as_array().unwrap().iter())
            .map(|f| f["name"].as_str().unwrap())
            .collect();
        found.sort_unstable();
        assert_eq!(found, ["Far", "Near"], "{v}");
        assert_eq!(rooms(&v).len(), 4, "{v}");
    }
}

/// The successors a continued search keeps of one state are counted, and no layout keeps more
#[test]
fn a_full_row_of_successors_starts_no_wider_search() {
    let dir = tempfile::tempdir().unwrap();
    let body = r"VARIABLES x, n
Init == x = 1 /\ n = 0
Next == /\ n < 9
        /\ \E a \in 1..1024 : a > n
        /\ \E b \in 1..1024 : b > n
        /\ \E c \in 1..1024 : c > n
        /\ n' = n + 1 /\ x' = x * 3
Inv == TRUE";
    let spec = write(dir.path(), "FullRow", body, PLAIN);
    let v = report(&spec, &["--cpu-backend", "jit", "--continue"], 1);
    assert_eq!(v["error"]["kind"], "encoding_overflow", "{v}");
    assert!(v["auto_widen"].is_null(), "{v}");
}
