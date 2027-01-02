//! A parallel interpreter search reports TLC's totals where a composition `A \cdot B` stops it
//!
//! TLC counts all of A's intermediate states as generated when a composition starts, whatever
//! successor of B stops it later. A worker can expand a row past the successor the search stops
//! at, so the totals must hold the compositions started up to that successor and no later one

#[path = "support/harness.rs"]
mod harness;

use std::path::Path;

use serde_json::{Value, json};

use harness::{closing, json, run};

/// Wide enough initially that the interpreter shares the first level across workers
const HEAD: &str = r"EXTENDS Integers, TLC
VARIABLES x, y
Init == x \in 0..39 /\ y = 0
A == y < 3 /\ y' \in {y + 1, y + 2} /\ x' = x
B == y' = y + 1 /\ x' \in {x, x + 1}
C == y < 3 /\ y' \in {y + 5, y + 6, y + 7} /\ x' = x
Two == (A \cdot B) \/ (C \cdot B)
Good == ~(x = 20 /\ y = 3)
";

const THREADS: [&str; 4] = ["1", "2", "4", "8"];

/// TLC's exit code, (generated, distinct, queue, depth) and the trace's (x, y), y or x null
/// where the successor left it unassigned
struct Answer {
    exit: i32,
    totals: (u64, u64, u64, u64),
    trace: &'static [(Option<i64>, Option<i64>)],
}

/// The definitions and cfg lines a case adds, and TLC's answer to it with one worker and
/// `-Dtlc2.tool.impl.Tool.cdot=true`
struct Case {
    name: &'static str,
    defs: &'static str,
    cfg: &'static str,
    tlc: Answer,
}

/// x = 19 reaches x = 20, y = 3 by the second successor of its first composition
const TO_GOOD: &[(Option<i64>, Option<i64>)] = &[(Some(19), Some(0)), (Some(20), Some(3))];

const CASES: &[Case] = &[
    Case {
        name: "OneComposition",
        defs: r"Next == A \cdot B",
        cfg: "INVARIANT Good\nCHECK_DEADLOCK FALSE\n",
        tlc: Answer {
            exit: 12,
            totals: (160, 82, 61, 2),
            trace: TO_GOOD,
        },
    },
    // the worker goes on into `C \cdot B`, whose three intermediates TLC never reaches
    Case {
        name: "LaterComposition",
        defs: "Next == Two",
        cfg: "INVARIANT Good\nCHECK_DEADLOCK FALSE\n",
        tlc: Answer {
            exit: 12,
            totals: (331, 142, 121, 2),
            trace: TO_GOOD,
        },
    },
    // the second of three compositions fails, after a plain action
    Case {
        name: "MiddleComposition",
        defs: r"Next == (A \cdot B) \/ (x' = x /\ y' = 9) \/ (C \cdot B) \/ (A \cdot A)
Mid == ~(x = 20 /\ y = 6)",
        cfg: "INVARIANT Mid\nCHECK_DEADLOCK FALSE\n",
        tlc: Answer {
            exit: 12,
            totals: (470, 182, 161, 2),
            trace: &[(Some(19), Some(0)), (Some(20), Some(6))],
        },
    },
    Case {
        name: "PlainAfterComposition",
        defs: r"Next == (A \cdot B) \/ (x' = x /\ y' = 9) \/ (C \cdot B)
Plain == ~(x = 20 /\ y = 9)",
        cfg: "INVARIANT Plain\nCHECK_DEADLOCK FALSE\n",
        tlc: Answer {
            exit: 12,
            totals: (367, 168, 146, 2),
            trace: &[(Some(20), Some(0)), (Some(20), Some(9))],
        },
    },
    // the coordinator checks the invariants of these once it knows which states are new
    Case {
        name: "InvariantReadsLevel",
        defs: "Next == Two\nLevelGood == TLCGet(\"level\") > 0 /\\ Good",
        cfg: "INVARIANT LevelGood\nCHECK_DEADLOCK FALSE\n",
        tlc: Answer {
            exit: 12,
            totals: (331, 142, 121, 2),
            trace: TO_GOOD,
        },
    },
    Case {
        name: "UnderView",
        defs: "Next == Two\nV == <<x, y>>",
        cfg: "INVARIANT Good\nVIEW V\nCHECK_DEADLOCK FALSE\n",
        tlc: Answer {
            exit: 12,
            totals: (331, 142, 121, 2),
            trace: TO_GOOD,
        },
    },
    // the successor that fails is one the constraint prunes
    Case {
        name: "UnderConstraint",
        defs: "Next == Two\nCon == y < 3",
        cfg: "INVARIANT Good\nCONSTRAINT Con\nCHECK_DEADLOCK FALSE\n",
        tlc: Answer {
            exit: 12,
            totals: (331, 61, 41, 2),
            trace: TO_GOOD,
        },
    },
    Case {
        name: "UnderActionConstraint",
        defs: "Next == Two\nActCon == y' < 3",
        cfg: "INVARIANT Good\nACTION_CONSTRAINT ActCon\nCHECK_DEADLOCK FALSE\n",
        tlc: Answer {
            exit: 12,
            totals: (331, 61, 41, 2),
            trace: TO_GOOD,
        },
    },
    Case {
        name: "BesideLiveness",
        defs: "Next == Two\nEv == <>(x > 100)",
        cfg: "INVARIANT Good\nPROPERTY Ev\nCHECK_DEADLOCK FALSE\n",
        tlc: Answer {
            exit: 12,
            totals: (331, 142, 121, 2),
            trace: TO_GOOD,
        },
    },
    Case {
        name: "ActionProperty",
        defs: "Next == Two\nP == [][~(x = 19 /\\ x' = 20 /\\ y' = 3)]_<<x, y>>",
        cfg: "PROPERTY P\nCHECK_DEADLOCK FALSE\n",
        tlc: Answer {
            exit: 13,
            totals: (331, 142, 121, 2),
            trace: TO_GOOD,
        },
    },
    Case {
        name: "ActionPropertyError",
        defs: "Next == Two
P == [][IF x = 19 /\\ x' = 20 /\\ y' = 3 THEN 1 \\div (y' - 3) = 0 ELSE TRUE]_<<x, y>>",
        cfg: "PROPERTY P\nCHECK_DEADLOCK FALSE\n",
        tlc: Answer {
            exit: 255,
            totals: (331, 142, 121, 2),
            trace: TO_GOOD,
        },
    },
    Case {
        name: "ConstraintError",
        defs: "Next == Two\nCon == IF x = 20 /\\ y = 3 THEN 1 \\div (y - 3) = 0 ELSE TRUE",
        cfg: "CONSTRAINT Con\nCHECK_DEADLOCK FALSE\n",
        tlc: Answer {
            exit: 255,
            totals: (331, 141, 121, 2),
            trace: TO_GOOD,
        },
    },
    Case {
        name: "ActionConstraintError",
        defs: "Next == Two
ActCon == IF x = 19 /\\ x' = 20 /\\ y' = 3 THEN 1 \\div (y' - 3) = 0 ELSE TRUE",
        cfg: "ACTION_CONSTRAINT ActCon\nCHECK_DEADLOCK FALSE\n",
        tlc: Answer {
            exit: 255,
            totals: (331, 141, 121, 2),
            trace: TO_GOOD,
        },
    },
    // the right operand raises after its composition's intermediates are counted
    Case {
        name: "RightOperandError",
        defs: r"BadB == y' = y + 1 /\ x' = IF x = 20 /\ y = 2 THEN 1 \div 0 ELSE x
Next == (A \cdot B) \/ (A \cdot BadB) \/ (C \cdot B)",
        cfg: "CHECK_DEADLOCK FALSE\n",
        tlc: Answer {
            exit: 255,
            totals: (429, 147, 126, 2),
            trace: &[(Some(20), Some(0))],
        },
    },
    // the left operand raises before any of its intermediates is counted
    Case {
        name: "LeftOperandError",
        defs: r"BadA == y' \in {y + 1, IF x = 20 THEN 1 \div 0 ELSE 2} /\ x' = x
Next == (A \cdot B) \/ (BadA \cdot B) \/ (C \cdot B)",
        cfg: "CHECK_DEADLOCK FALSE\n",
        tlc: Answer {
            exit: 255,
            totals: (466, 147, 126, 2),
            trace: &[(Some(20), Some(0))],
        },
    },
    // the worker goes on past the false invariant to an error TLC never reaches
    Case {
        name: "ErrorAfterInvariant",
        defs: r"BadB == y' = y + 1 /\ x' = IF x = 19 THEN 1 \div 0 ELSE x
Next == (A \cdot B) \/ (C \cdot BadB)",
        cfg: "INVARIANT Good\nCHECK_DEADLOCK FALSE\n",
        tlc: Answer {
            exit: 12,
            totals: (274, 139, 118, 2),
            trace: TO_GOOD,
        },
    },
    Case {
        name: "IncompleteSuccessor",
        defs: r"PartB == y' = y + 1 /\ (x = 20 \/ x' = x)
Next == (A \cdot B) \/ (A \cdot PartB) \/ (C \cdot B)",
        cfg: "CHECK_DEADLOCK FALSE\n",
        tlc: Answer {
            exit: 75,
            totals: (429, 147, 126, 2),
            trace: &[(Some(20), Some(0)), (None, Some(2))],
        },
    },
    // x = 20 has intermediates but no successor, which is no deadlock; x = 30 has neither
    Case {
        name: "DeadlockAfterEmptyComposition",
        defs: r"SomeB == x # 20 /\ B
Next == (x # 30 /\ y = 0 /\ (A \cdot SomeB)) \/ (y > 0 /\ UNCHANGED <<x, y>>)",
        cfg: "CHECK_DEADLOCK TRUE\n",
        tlc: Answer {
            exit: 11,
            totals: (216, 102, 71, 2),
            trace: &[(Some(30), Some(0))],
        },
    },
    Case {
        name: "Passes",
        defs: "Next == Two\nLow == y < 99",
        cfg: "INVARIANT Low\nCHECK_DEADLOCK FALSE\n",
        tlc: Answer {
            exit: 0,
            totals: (1255, 414, 0, 3),
            trace: &[],
        },
    },
];

/// `check --json` on the interpreter with `threads` workers: its exit code and report
fn check(dir: &Path, name: &str, threads: &str, extra: &[&str]) -> (Option<i32>, Value) {
    let path = |ext: &str| {
        let file = dir.join(format!("{name}.{ext}"));
        file.to_str().expect("a UTF-8 path").to_owned()
    };
    let (tla, cfg) = (path("tla"), path("cfg"));
    let mut args = vec![
        "check",
        &tla,
        &cfg,
        "--cpu",
        "--cpu-backend",
        "interp",
        "--threads",
        threads,
        "--json",
    ];
    args.extend(extra);
    let out = run(&args);
    (out.status.code(), json(&out))
}

fn write(dir: &Path, name: &str, module: &str, cfg: &str) {
    let tla = format!("---- MODULE {name} ----\n{module}\n====\n");
    std::fs::write(dir.join(format!("{name}.tla")), tla).expect("write the spec");
    let cfg = format!("INIT Init\nNEXT Next\n{cfg}");
    std::fs::write(dir.join(format!("{name}.cfg")), cfg).expect("write the config");
}

fn totals(v: &Value) -> (u64, u64, u64, u64) {
    let s = closing(v);
    let n = |k: &str| s[k].as_u64().unwrap_or_else(|| panic!("{k}: {v}"));
    (n("generated"), n("distinct"), n("queue"), n("depth"))
}

/// The (x, y) of each state of the report's trace, none where it has no trace
fn trace(v: &Value) -> Vec<Value> {
    let states = v["trace"].as_array().map_or(&[][..], Vec::as_slice);
    states
        .iter()
        .map(|s| json!([s["vars"]["x"], s["vars"]["y"]]))
        .collect()
}

/// Every thread count gives TLC's exit code, totals and trace, and one worker's failure
#[test]
fn a_stopped_composition_counts_as_tlc_does_on_any_number_of_threads() {
    let dir = tempfile::tempdir().expect("temp dir");
    let mut wrong = Vec::new();
    for c in CASES {
        write(dir.path(), c.name, &format!("{HEAD}{}", c.defs), c.cfg);
        let want: Vec<Value> = c.tlc.trace.iter().map(|&(x, y)| json!([x, y])).collect();
        let (_, one) = check(dir.path(), c.name, "1", &[]);
        for threads in THREADS {
            let (exit, v) = check(dir.path(), c.name, threads, &[]);
            let got = (exit, totals(&v), trace(&v));
            if got != (Some(c.tlc.exit), c.tlc.totals, want.clone()) {
                wrong.push(format!("{} --threads {threads}: {got:?}", c.name));
            }
            for part in ["result", "violation", "error", "trace"] {
                assert_eq!(v[part], one[part], "{} {part} --threads {threads}", c.name);
            }
        }
    }
    assert!(wrong.is_empty(), "not TLC's answer:\n{}", wrong.join("\n"));
}

/// Under SYMMETRY a worker cannot tell which orbits are new, so the coordinator checks their
/// invariants: TLC 2.19 stops with 449 states generated
#[test]
fn a_stopped_composition_counts_as_tlc_does_under_symmetry() {
    let dir = tempfile::tempdir().expect("temp dir");
    let module = r"EXTENDS Integers, TLC
CONSTANTS P, p1, p2
VARIABLES x, y, p
Init == x \in 0..39 /\ y = 0 /\ p = p1
A == y < 3 /\ y' \in {y + 1, y + 2} /\ x' = x /\ p' \in P
B == y' = y + 1 /\ x' \in {x, x + 1} /\ p' = p
C == y < 3 /\ y' \in {y + 5, y + 6, y + 7} /\ x' = x /\ p' = p
Next == (A \cdot B) \/ (C \cdot B)
Good == ~(x = 20 /\ y = 3)
Perms == Permutations(P)";
    let cfg = "CONSTANTS p1 = p1 p2 = p2 P = {p1, p2}\nSYMMETRY Perms\nINVARIANT Good\nCHECK_DEADLOCK FALSE\n";
    write(dir.path(), "Orbits", module, cfg);
    let (_, one) = check(dir.path(), "Orbits", "1", &[]);
    for threads in THREADS {
        let (exit, v) = check(dir.path(), "Orbits", threads, &[]);
        assert_eq!(exit, Some(12), "--threads {threads}: {v}");
        assert_eq!(totals(&v), (449, 142, 121, 2), "--threads {threads}: {v}");
        assert_eq!(trace(&v), [json!([19, 0]), json!([20, 3])], "{v}");
        assert_eq!(v["trace"], one["trace"], "--threads {threads}");
    }
}

/// `--continue` explores past the false invariant, so its totals hold every composition
#[test]
fn a_continued_composition_counts_as_tlc_does_on_any_number_of_threads() {
    let dir = tempfile::tempdir().expect("temp dir");
    let cfg = "INVARIANT Good\nCHECK_DEADLOCK FALSE\n";
    write(dir.path(), "Goes", &format!("{HEAD}Next == Two"), cfg);
    let (one_exit, one) = check(dir.path(), "Goes", "1", &["--continue"]);
    for threads in THREADS {
        let (exit, v) = check(dir.path(), "Goes", threads, &["--continue"]);
        assert_eq!(exit, one_exit, "--threads {threads}: {v}");
        assert_eq!(v["result"], one["result"], "--threads {threads}: {v}");
        assert_eq!(totals(&v), (1255, 414, 0, 3), "--threads {threads}: {v}");
        assert_eq!(trace(&v), trace(&one), "--threads {threads}");
    }
}

fn check_composition(body: &str, cfg: &str, exit: i32, want: (u64, u64, u64), trace: &[i64]) {
    check_composition_mode(body, cfg, exit, want, trace, &[]);
}

fn check_composition_mode(
    body: &str,
    cfg: &str,
    exit: i32,
    want: (u64, u64, u64),
    trace: &[i64],
    opts: &[&str],
) {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    std::fs::write(
        root.join("Composition.tla"),
        format!("---- MODULE Composition ----\nEXTENDS Integers, TLC\n{body}\n====\n"),
    )
    .unwrap();
    std::fs::write(
        root.join("Composition.cfg"),
        format!("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n{cfg}\n"),
    )
    .unwrap();
    for backend in harness::active_backends(&["interp", "jit", "rustc", "auto"]) {
        for storage in [
            &[][..],
            &["--compact", "64"],
            &["--spill", "spill", "--spill-ram", "0"],
        ] {
            if backend == "interp" && !storage.is_empty() {
                continue;
            }
            let mut cmd = harness::tier0(&[
                "check",
                "Composition.tla",
                "--cpu",
                "--cpu-backend",
                backend,
                "--threads",
                "1",
                "--json",
            ]);
            cmd.current_dir(root)
                .args(storage)
                .args(opts)
                .env("WARPSPEC_NO_GPU", "1")
                .env("WARPSPEC_CACHE_DIR", harness::cache_dir());
            let out = cmd.output().unwrap();
            let v = json(&out);
            let at = format!("{body}\n{backend} {storage:?}: {v}");
            assert_eq!(out.status.code(), Some(exit), "{at}");
            assert_eq!(v["exit_code"], exit, "{at}");
            if backend != "auto" {
                assert_eq!(v["cpu_backend"], backend, "{at}");
            }
            let stats = [&v["stopped_bfs"], &v["runner"]["stopped_bfs"], &v["stats"]]
                .into_iter()
                .find(|s| s.is_object())
                .unwrap_or_else(|| panic!("{at}"));
            assert_eq!(stats["generated"], want.0, "{at}");
            assert_eq!(stats["distinct"], want.1, "{at}");
            assert_eq!(stats["depth"], want.2, "{at}");
            if exit == 0 {
                assert_eq!(v["result"], "ok", "{at}");
            } else {
                let got: Vec<_> = v["trace"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .map(|s| s["vars"]["x"].as_i64().unwrap())
                    .collect();
                assert_eq!(got, trace, "{at}");
                match exit {
                    12 => assert_eq!(v["violation"]["property"], "Inv", "{at}"),
                    13 => assert_eq!(v["violation"]["property"], "Joined", "{at}"),
                    14 => assert_eq!(v["error"]["kind"], "assert", "{at}"),
                    255 => assert_eq!(v["error"]["kind"], "composed_evaluation", "{at}"),
                    75 => assert_eq!(v["error"]["kind"], "next_evaluation", "{at}"),
                    _ => panic!("{at}"),
                }
            }
        }
    }
}

#[test]
fn intermediate_states_count_without_becoming_successors() {
    let body = r"VARIABLE x
Init == x = 0
A == x < 3 /\ x' = x + 1
B == x' = x + 1
Next == A \cdot B
Even == x % 2 = 0
Inv == x < 4";
    check_composition(body, "INVARIANT Even", 0, (5, 3, 3), &[]);
    check_composition(body, "INVARIANT Even Inv", 12, (5, 3, 3), &[0, 2, 4]);
    check_composition_mode(
        body,
        "INVARIANT Even Inv",
        12,
        (5, 3, 3),
        &[0, 2, 4],
        &["--continue"],
    );
}

#[test]
fn nested_walks_only_count_outer_intermediates() {
    for next in [r"(A \cdot B) \cdot C", r"A \cdot (B \cdot C)"] {
        let body = format!(
            r"VARIABLE x
Init == x = 0
A == x = 0 /\ x' = 1
B == x' = x + 2
C == x' = x * 2
Next == {next}
Inv == x \in {{0,6}}"
        );
        check_composition(&body, "INVARIANT Inv", 0, (3, 2, 2), &[]);
    }
}

#[test]
fn duplicate_paths_and_quantified_choices() {
    check_composition(
        r"VARIABLE x
Init == x = 0
A == x' \in {1,2} \/ x' = 1
B == \E i \in 1..2 : x' = x + i
Next == x = 0 /\ (A \cdot B)
Inv == x = 0 \/ x \in 2..4",
        "INVARIANT Inv",
        0,
        (10, 4, 2),
        &[],
    );
}

#[test]
fn increment_and_reduce() {
    check_composition(
        r"VARIABLES x, y
Init == x = 0 /\ y = 0
Inc(i) == x' = x + i /\ UNCHANGED y
Reduce == UNCHANGED x /\ y' = x % 2
Next == x < 3 /\ (\E i \in 1..2 : Inc(i) \cdot Reduce)
Inv == y = x % 2",
        "INVARIANT Inv",
        0,
        (13, 5, 3),
        &[],
    );
}

#[test]
fn partial_successor_and_primed_reads() {
    check_composition(
        r"VARIABLES x, y, z
Init == x = 0 /\ y = 0 /\ z = 0
A == x' = 1 /\ UNCHANGED z
B == x' = x + y /\ z' = x' + x
Next == x = 0 /\ y' = 2 /\ (A \cdot B)
Inv == x = 0 \/ (x = 1 /\ y = 2 /\ z = 2)",
        "INVARIANT Inv",
        0,
        (3, 2, 2),
        &[],
    );
}

#[test]
fn a_composition_answers_beside_checks_of_the_outer_step() {
    let body = |next| {
        format!(
            r"VARIABLE x
Init == x = 0
A == x' = 1
B == x' = 0
Step == x' = x
Inv == TRUE
Safe == [][Step]_x
Joined == [][A \cdot B]_x
Next == {next}"
        )
    };
    check_composition(
        &body(r"ENABLED (A \cdot B) /\ UNCHANGED x"),
        "",
        0,
        (2, 1, 1),
        &[],
    );
    check_composition(
        &body(r"A \cdot B"),
        "ACTION_CONSTRAINT Step",
        0,
        (3, 1, 1),
        &[],
    );
    check_composition(&body(r"A \cdot B"), "PROPERTY Safe", 0, (3, 1, 1), &[]);
    check_composition(&body("A"), "PROPERTY Joined", 13, (2, 2, 2), &[0, 1]);
}

#[test]
fn declines_effects_in_a_composition() {
    for next in [r"(PrintT(x) /\ A) \cdot B", r"A \cdot (PrintT(x) /\ B)"] {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        std::fs::write(
            root.join("Refuse.tla"),
            format!(
                r"---- MODULE Refuse ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
A == x' = 1
B == x' = 0
Next == {next}
====
"
            ),
        )
        .unwrap();
        std::fs::write(root.join("Refuse.cfg"), "INIT Init\nNEXT Next\n").unwrap();
        for backend in harness::active_backends(&["jit", "rustc"]) {
            let out = harness::warpspec(&[
                "check",
                "Refuse.tla",
                "--cpu",
                "--cpu-backend",
                backend,
                "--threads",
                "1",
                "--json",
            ])
            .current_dir(root)
            .env("WARPSPEC_CACHE_DIR", harness::cache_dir())
            .output()
            .unwrap();
            let report = json(&out);
            assert_eq!(out.status.code(), Some(1), "{next}: {report}");
            assert_eq!(report["error"]["kind"], "generation", "{next}: {report}");
            assert!(
                report["stats"].is_null() && report["trace"].is_null(),
                "{report}"
            );
            assert_eq!(report["prints"], serde_json::json!([]), "{report}");
        }
    }
}

#[test]
fn no_intermediate_skips_the_right_action() {
    check_composition(
        r"VARIABLE x
Init == x = 0
A == x > 0 /\ UNCHANGED x
B == x' = 1 \div x
Next == A \cdot B",
        "",
        0,
        (1, 1, 1),
        &[],
    );
}

#[test]
fn errors_follow_operand_order() {
    for (next, exit, generated) in [
        (
            r#"((x' = 1) \/ (Assert(FALSE, "left") /\ x' = 0)) \cdot (x' = 1 \div 0)"#,
            14,
            1,
        ),
        (
            r#"(x' = 1) \cdot (Assert(x = 0, "right") /\ x' = 2)"#,
            14,
            2,
        ),
        (r"(x' = 1) \cdot (x' = 1 \div (x - 1))", 255, 2),
        (r"((x' = 1) \/ (x' = 1 \div x)) \cdot UNCHANGED x", 255, 1),
        (r"(x' = 1) \cdot (x' = CHOOSE i \in {} : TRUE)", 75, 2),
    ] {
        check_composition(
            &format!("VARIABLE x\nInit == x = 0\nNext == {next}"),
            "",
            exit,
            (generated, 1, 1),
            &[0],
        );
    }
}
