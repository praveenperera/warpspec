//! Layout selection is complete before search. No overflow starts another compiled run

#[path = "support/harness.rs"]
mod harness;

use harness::{AUTO_COLD, counts, json, run, stdout};
use serde_json::Value;

fn check(name: &str, backend: &str, extra: &[&str], exit: i32) -> Value {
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
    assert!(v["auto_widen"].is_null(), "{v}");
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
<<<<<<< 8a7564f476a9cb68fcb3bd866ccadc7956451f6e
        let flags = [flags, &["--no-auto-widen"]].concat();
        for backend in crate::harness::active_backends(&[AUTO_COLD, "auto", "jit", "rustc"]) {
            let v = check(name, backend, &flags, 1);
            validator.validate(&v).unwrap();
            assert_eq!(v["result"], "stopped");
            assert_eq!(v["error"]["kind"], "encoding_overflow");
            assert_eq!(v["error"]["cause"]["kind"], kind);
            assert_eq!(v["error"]["cause"]["at"], at);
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
                assert!(v[field].is_null(), "{field}: {v}");
||||||| 7e32ce302
        let flags = [flags, &["--no-auto-widen"]].concat();
        for backend in [AUTO_COLD, "auto", "jit", "rustc"] {
            let v = check(name, backend, &flags, 1);
            validator.validate(&v).unwrap();
            assert_eq!(v["result"], "stopped");
            assert_eq!(v["error"]["kind"], "encoding_overflow");
            assert_eq!(v["error"]["cause"]["kind"], kind);
            assert_eq!(v["error"]["cause"]["at"], at);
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
                assert!(v[field].is_null(), "{field}: {v}");
=======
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
>>>>>>> 91f62232cf46e4e0d27d8b655573aaa8b28a7d88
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
        for backend in [AUTO_COLD, "interp"] {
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
