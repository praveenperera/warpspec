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
