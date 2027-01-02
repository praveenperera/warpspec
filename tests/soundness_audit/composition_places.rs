//! `A \cdot B` wherever a check may hold one: under ENABLED, in fairness, in a PROPERTY or a
//! constraint, nested, beside checks of the step it makes, over a set known only at run time,
//! and on values inside containers
//!
//! Each case holds TLC's answer (2026.12.01, one worker, `-Dtlc2.tool.impl.Tool.cdot=true`) on
//! the interpreter, the default check and the JIT in memory, in the compact set and spilled.
//! The rustc runner takes long to build, so it checks the first case of each table

use serde_json::Value;

use crate::harness::{AUTO_COLD, json, run};
use crate::support::{arg, stop_totals, write_spec};

/// The variables and initial state of most cases
const XY: &str = r"VARIABLES x, y
vars == <<x, y>>
Init == x = 0 /\ y = 0";

struct Case {
    name: &'static str,
    state: &'static str,
    defs: &'static str,
    cfg: &'static str,
    exit: i32,
    /// Generated and distinct, where TLC gives them
    counts: Option<(u64, u64)>,
    /// Of a search that finished, else 0
    depth: u64,
    /// The values of the variables in each state, as they are declared
    trace: &'static [&'static str],
}

impl Case {
    fn variables(&self) -> Vec<&str> {
        let declared = self.state.split("VARIABLES ").nth(1).expect("variables");
        declared
            .lines()
            .next()
            .expect("a line")
            .split(", ")
            .collect()
    }

    /// What differs from TLC's answer in `v`
    fn differs(&self, code: Option<i32>, v: &Value) -> Vec<String> {
        let mut why = Vec::new();
        if code != Some(self.exit) {
            why.push(format!("exit {code:?}, TLC {}", self.exit));
        }
        let totals = match v["stats"].is_object() {
            true => &v["stats"],
            false => stop_totals(v),
        };
        if let Some((generated, distinct)) = self.counts
            && (totals["generated"] != generated || totals["distinct"] != distinct)
        {
            why.push(format!("totals {totals}, TLC {generated}/{distinct}"));
        }
        if self.depth != 0 && totals["depth"] != self.depth {
            why.push(format!("depth {}, TLC {}", totals["depth"], self.depth));
        }
        let lasso = &v["lasso_trace"];
        let parts = match lasso.is_object() {
            true => vec![&lasso["stem"], &lasso["cycle"]],
            false => vec![&v["trace"]],
        };
        let trace: Vec<String> = (parts.iter())
            .filter_map(|p| p.as_array())
            .flatten()
            .map(|s| {
                let value = |x: &&str| {
                    let text = s["tla"][*x].as_str().unwrap_or("unassigned");
                    text.split_whitespace().collect::<String>()
                };
                let values: Vec<String> = self.variables().iter().map(value).collect();
                values.join(" ")
            })
            .collect();
        if trace != self.trace {
            why.push(format!("trace {trace:?}, TLC {:?}", self.trace));
        }
        why
    }
}

fn answers(cases: &[Case]) {
    let dir = tempfile::tempdir().expect("temp dir");
    let mut failures = Vec::new();
    for (i, c) in cases.iter().enumerate() {
        let tla = format!(
            "---- MODULE {} ----\nEXTENDS Integers, Sequences, FiniteSets, TLC\n{}\n{}\n====\n",
            c.name, c.state, c.defs
        );
        let start = match c.cfg.contains("SPECIFICATION") {
            true => "",
            false => "INIT Init\nNEXT Next\n",
        };
        let cfg = format!("{start}CHECK_DEADLOCK FALSE\n{}\n", c.cfg);
        let (spec, conf) = write_spec(dir.path(), c.name, &tla, &cfg);
        let spill = dir.path().join(format!("{}-spill", c.name));
        let compact: &[&str] = &["--compact", "64"];
        let spilled = [compact, &["--spill", arg(&spill), "--spill-ram", "0"]].concat();
        let mut runs: Vec<(&str, &[&str])> = vec![
            ("interp", &[]),
            (AUTO_COLD, &[]),
            ("jit", &[]),
            ("jit", compact),
            ("jit", &spilled),
        ];
        if i == 0 {
            let rustc = crate::harness::active_backends(&["rustc"]);
            runs.extend(rustc.into_iter().map(|backend| (backend, &[] as &[&str])));
        }
        for (backend, storage) in runs {
            let mut args = vec![
                "check",
                arg(&spec),
                arg(&conf),
                "--cpu",
                "--threads",
                "1",
                "--cpu-backend",
                backend,
                "--json",
            ];
            args.extend(storage);
            let out = run(&args);
            let v = json(&out);
            let why = c.differs(out.status.code(), &v);
            if !why.is_empty() {
                let at = format!("{} {backend} {storage:?}", c.name);
                failures.push(format!("{at}: {}: {v}", why.join("; ")));
            }
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

/// `Tool.enabled` walks A from the current state, where a variable assigned before the composition
/// holds its value there, and searches B and the conjuncts after it from each state A leaves
#[test]
fn a_composition_under_enabled_searches_tlcs_states() {
    answers(&[
        Case {
            name: "EnAB",
            state: XY,
            defs: r"A == x' = x + 1 /\ y' = y
B == x' = 2 * x /\ y' = y + 1
Next == x < 3 /\ x' = x + 1 /\ y' = x
E == x < 3 => ENABLED (A \cdot (B /\ x' < 5))",
            cfg: "INVARIANT E",
            exit: 12,
            counts: Some((3, 3)),
            depth: 0,
            trace: &["0 0", "1 0", "2 1"],
        },
        Case {
            name: "EnBA",
            state: XY,
            defs: r"A == x' = x + 1 /\ y' = y
B == x' = 2 * x /\ y' = y + 1
Next == x < 3 /\ x' = x + 1 /\ y' = x
E == x < 2 => ENABLED (B \cdot (A /\ x' < 4))",
            cfg: "INVARIANT E",
            exit: 0,
            counts: Some((4, 4)),
            depth: 4,
            trace: &[],
        },
        Case {
            name: "EnPart",
            state: XY,
            defs: r"Next == x < 3 /\ x' = x + 1 /\ y' = x
A == x' = x + 1
B == x' = x + y
E == ENABLED (A \cdot B)",
            cfg: "INVARIANT E",
            exit: 75,
            counts: Some((1, 1)),
            depth: 0,
            trace: &["0 0"],
        },
        Case {
            name: "EnPartOk",
            state: XY,
            defs: r"Next == x < 3 /\ x' = x + 1 /\ y' = x
A == x' = x + 1
B == x' = x + 1
E == ENABLED (A \cdot B)",
            cfg: "INVARIANT E",
            exit: 0,
            counts: Some((4, 4)),
            depth: 4,
            trace: &[],
        },
        Case {
            name: "EnSwapPart",
            state: XY,
            defs: r"Next == x < 3 /\ x' = x + 1 /\ y' = x
A == x' = x + 1
B == x' = x + 1 /\ y' = 3
E == ENABLED (B \cdot A)",
            cfg: "INVARIANT E",
            exit: 0,
            counts: Some((4, 4)),
            depth: 4,
            trace: &[],
        },
        Case {
            name: "EnRestFirst",
            state: XY,
            defs: r"Next == x < 3 /\ x' = x + 1 /\ y' = x
A == x' = x + 1
B == x' = x + 1
E == ENABLED (y' = 7 /\ (A \cdot B) /\ x' = x + 1)",
            cfg: "INVARIANT E",
            exit: 0,
            counts: Some((4, 4)),
            depth: 4,
            trace: &[],
        },
        Case {
            name: "EnSeedFull",
            state: XY,
            defs: r"Next == x < 3 /\ x' = x + 1 /\ y' = x
E == ENABLED (x' = 1 /\ y' = 1 /\ ((x' = x /\ y' = y) \cdot (x' = 1)))",
            cfg: "INVARIANT E",
            exit: 0,
            counts: Some((4, 4)),
            depth: 4,
            trace: &[],
        },
        Case {
            name: "EnSeedFullBad",
            state: XY,
            defs: r"Next == x < 3 /\ x' = x + 1 /\ y' = x
E == ENABLED (x' = 1 /\ y' = 1 /\ ((x' = x + 1 /\ y' = y) \cdot (x' = 1)))",
            cfg: "INVARIANT E",
            exit: 12,
            counts: None,
            depth: 0,
            trace: &["0 0"],
        },
        Case {
            name: "EnSeedFork",
            state: XY,
            defs: r"Next == x < 3 /\ x' = x + 1 /\ y' = x
E == ENABLED (x' = 1 /\ y' = 1 /\ ((x' = x \/ x' = 9) \cdot (x' = 1)))",
            cfg: "INVARIANT E",
            exit: 0,
            counts: Some((4, 4)),
            depth: 4,
            trace: &[],
        },
        Case {
            name: "EnNestL",
            state: XY,
            defs: r"A == x' = x + 1 /\ y' = y
B == x' = 2 * x /\ y' = y + 1
Next == x < 3 /\ x' = x + 1 /\ y' = x
E == ENABLED ((A \cdot A) \cdot (B /\ x' < 9))",
            cfg: "INVARIANT E",
            exit: 12,
            counts: Some((4, 4)),
            depth: 0,
            trace: &["0 0", "1 0", "2 1", "3 2"],
        },
        Case {
            name: "EnNestR",
            state: XY,
            defs: r"A == x' = x + 1 /\ y' = y
B == x' = 2 * x /\ y' = y + 1
Next == x < 3 /\ x' = x + 1 /\ y' = x
E == ENABLED (A \cdot (A \cdot (B /\ x' < 9)))",
            cfg: "INVARIANT E",
            exit: 12,
            counts: Some((4, 4)),
            depth: 0,
            trace: &["0 0", "1 0", "2 1", "3 2"],
        },
        Case {
            name: "EnInEn",
            state: XY,
            defs: r"A == x' = x + 1 /\ y' = y
B == x' = 2 * x /\ y' = y + 1
Next == x < 3 /\ x' = x + 1 /\ y' = x
E == ENABLED (A \cdot (B /\ ENABLED (A /\ x' < 4)))",
            cfg: "INVARIANT E",
            exit: 12,
            counts: Some((3, 3)),
            depth: 0,
            trace: &["0 0", "1 0", "2 1"],
        },
        Case {
            name: "EnAngle",
            state: XY,
            defs: r"A == x' = x + 1 /\ y' = y
B == x' = 2 * x /\ y' = y + 1
Next == x < 3 /\ x' = x + 1 /\ y' = x
E == ENABLED <<A \cdot B>>_x",
            cfg: "INVARIANT E",
            exit: 0,
            counts: Some((4, 4)),
            depth: 4,
            trace: &[],
        },
        Case {
            name: "EnAngleSame",
            state: XY,
            defs: r"Next == x < 3 /\ x' = x + 1 /\ y' = x
A == x' = x + 1 /\ y' = y
S == UNCHANGED vars
E == ENABLED <<A \cdot S>>_vars",
            cfg: "INVARIANT E",
            exit: 12,
            counts: None,
            depth: 0,
            trace: &["0 0"],
        },
        Case {
            name: "EnSquare",
            state: XY,
            defs: r"Next == x < 3 /\ x' = x + 1 /\ y' = x
A == x' = x + 1 /\ y' = y
E == ENABLED (A \cdot [x = 2 /\ A]_vars)",
            cfg: "INVARIANT E",
            exit: 0,
            counts: Some((4, 4)),
            depth: 4,
            trace: &[],
        },
        Case {
            name: "EnBDyn",
            state: XY,
            defs: r"Next == x < 3 /\ x' = x + 1 /\ y' = x
A == x' = x + 1 /\ y' = y
E == ENABLED (A \cdot (\E i \in 1..x : i > 2 /\ x' = i /\ y' = y))",
            cfg: "INVARIANT E",
            exit: 12,
            counts: None,
            depth: 0,
            trace: &["0 0"],
        },
        Case {
            name: "EnNotBool",
            state: XY,
            defs: r"Next == x < 3 /\ x' = x + 1 /\ y' = x
A == x' = x + 1 /\ y' = y
E == ENABLED (A \cdot (x + 1))",
            cfg: "INVARIANT E",
            exit: 75,
            counts: Some((1, 1)),
            depth: 0,
            trace: &["0 0"],
        },
        Case {
            name: "EnLetIn",
            state: XY,
            defs: r"Next == x < 3 /\ x' = x + 1 /\ y' = x
E == ENABLED ((x' = x + 1 /\ y' = y) \cdot (LET d == x IN x' = d /\ y' = d /\ d < 3))",
            cfg: "INVARIANT E",
            exit: 12,
            counts: Some((3, 3)),
            depth: 0,
            trace: &["0 0", "1 0", "2 1"],
        },
        Case {
            name: "NextEnCdot",
            state: XY,
            defs: r"A == x' = x + 1 /\ y' = y
B == x' = 2 * x /\ y' = y + 1
Next == x < 9 /\ ENABLED (A \cdot (B /\ x' < 9)) /\ x' = x + 1 /\ y' = y",
            cfg: "",
            exit: 0,
            counts: Some((5, 5)),
            depth: 5,
            trace: &[],
        },
        Case {
            name: "NextEnAfter",
            state: XY,
            defs: r"A == x' = x + 1 /\ y' = y
B == x' = 2 * x /\ y' = y + 1
Next == x < 9 /\ (A \cdot B) /\ ENABLED (A /\ x' < 4)",
            cfg: "",
            exit: 0,
            counts: Some((4, 2)),
            depth: 2,
            trace: &[],
        },
    ]);
}

/// Only an error that leaves a composition of Next itself has the class of a composed one
#[test]
fn an_error_under_enabled_in_next_keeps_its_class() {
    answers(&[
        Case {
            name: "NextEnCdotErr",
            state: XY,
            defs: r"Next == x < 9 /\ ENABLED ((x' = 1 \div x /\ y' = 0) \cdot TRUE) /\ x' = x + 1 /\ y' = y",
            cfg: "",
            exit: 255,
            counts: Some((1, 1)),
            depth: 0,
            trace: &["0 0"],
        },
        Case {
            name: "NextEnCdotErrB",
            state: XY,
            defs: r"Next == x < 9 /\ ENABLED ((x' = x /\ y' = 0) \cdot (x' = 1 \div x /\ y' = 0)) /\ x' = x + 1 /\ y' = y",
            cfg: "",
            exit: 255,
            counts: Some((1, 1)),
            depth: 0,
            trace: &["0 0"],
        },
        Case {
            name: "NextErrEnInA",
            state: XY,
            defs: r"Next == x < 9 /\ ((ENABLED (x' = 1 \div x /\ y' = 0) /\ x' = 1 /\ y' = 0) \cdot (x' = x + 1 /\ y' = y))",
            cfg: "",
            exit: 255,
            counts: Some((1, 1)),
            depth: 0,
            trace: &["0 0"],
        },
        Case {
            name: "NextErrInA",
            state: XY,
            defs: r"Next == x < 9 /\ ((x' = 1 \div x /\ y' = 0) \cdot (x' = x + 1 /\ y' = y))",
            cfg: "",
            exit: 255,
            counts: Some((1, 1)),
            depth: 0,
            trace: &["0 0"],
        },
        Case {
            name: "NextErrInB",
            state: XY,
            defs: r"Next == x < 9 /\ ((x' = x + 1 /\ y' = 0) \cdot (x' = 1 \div (x - 2) /\ y' = y))",
            cfg: "",
            exit: 0,
            counts: Some((5, 2)),
            depth: 2,
            trace: &[],
        },
        Case {
            name: "NextErrInRest",
            state: XY,
            defs: r"Next == ((x' = x + 1 /\ y' = 0) \cdot (x' = x + 1 /\ y' = y)) /\ 1 \div (x - 2) < 9",
            cfg: "",
            exit: 255,
            counts: Some((3, 2)),
            depth: 0,
            trace: &["0 0", "2 0"],
        },
        Case {
            name: "NextBoolErr",
            state: XY,
            defs: r"Next == x < 9 /\ x' = x + 1 /\ y' = y /\ ((x' = 1 \div x /\ y' = 0) \cdot TRUE)",
            cfg: "",
            exit: 255,
            counts: Some((1, 1)),
            depth: 0,
            trace: &["0 0"],
        },
        Case {
            name: "NextBoolErrB",
            state: XY,
            defs: r"Next == x < 9 /\ x' = x + 1 /\ y' = y /\ ((x' = x /\ y' = 0) \cdot (1 \div x = 1))",
            cfg: "",
            exit: 255,
            counts: Some((1, 1)),
            depth: 0,
            trace: &["0 0"],
        },
    ]);
}

/// `Tool.eval` walks A towards an empty state and tests B on the step from each state A leaves,
/// in a PROPERTY, a constraint or once Next has assigned every variable
#[test]
fn a_composition_as_a_boolean_tests_the_step() {
    answers(&[
        Case {
            name: "PropOk",
            state: XY,
            defs: r"A == x' = x + 1 /\ y' = y
B == x' = 2 * x /\ y' = y + 1
Next == x < 3 /\ (A \cdot B)
P == [][A \cdot B]_vars",
            cfg: "PROPERTY P",
            exit: 0,
            counts: Some((5, 3)),
            depth: 3,
            trace: &[],
        },
        Case {
            name: "PropSwap",
            state: XY,
            defs: r"A == x' = x + 1 /\ y' = y
B == x' = 2 * x /\ y' = y + 1
Next == x < 3 /\ (A \cdot B)
P == [][B \cdot A]_vars",
            cfg: "PROPERTY P",
            exit: 13,
            counts: Some((3, 2)),
            depth: 0,
            trace: &["0 0", "2 1"],
        },
        Case {
            name: "PropReorder",
            state: XY,
            defs: r"A == y' = y /\ x' = x + 1
B == y' = y + 1 /\ x' = 2 * x
Next == (A \cdot B) /\ x < 3
P == [][A \cdot B]_vars",
            cfg: "PROPERTY P",
            exit: 0,
            counts: Some((4, 2)),
            depth: 2,
            trace: &[],
        },
        Case {
            name: "PropNot",
            state: XY,
            defs: r"A == x' = x + 1 /\ y' = y
B == x' = 2 * x /\ y' = y + 1
Next == x < 3 /\ x' = x + 1 /\ y' = x
P == [][~(A \cdot B)]_vars",
            cfg: "PROPERTY P",
            exit: 0,
            counts: Some((4, 4)),
            depth: 4,
            trace: &[],
        },
        Case {
            name: "PropNestL",
            state: XY,
            defs: r"A == x' = x + 1 /\ y' = y
B == x' = 2 * x /\ y' = y + 1
Next == x < 3 /\ x' = x + 1 /\ y' = x
P == [][(A \cdot A) \cdot B]_vars",
            cfg: "PROPERTY P",
            exit: 13,
            counts: Some((2, 2)),
            depth: 0,
            trace: &["0 0", "1 0"],
        },
        Case {
            name: "PropErrB",
            state: XY,
            defs: r"Next == x < 3 /\ x' = x + 1 /\ y' = x
A == x' = x /\ y' = y
P == [][A \cdot (1 \div x = 1)]_vars",
            cfg: "PROPERTY P",
            exit: 255,
            counts: Some((2, 2)),
            depth: 0,
            trace: &["0 0", "1 0"],
        },
        Case {
            name: "PropNotBool",
            state: XY,
            defs: r"Next == x < 3 /\ x' = x + 1 /\ y' = x
A == x' = x /\ y' = y
P == [][A \cdot (x + 1)]_vars",
            cfg: "PROPERTY P",
            exit: 75,
            counts: Some((2, 2)),
            depth: 0,
            trace: &["0 0", "1 0"],
        },
        Case {
            name: "PropPartRead",
            state: XY,
            defs: r"Next == x < 3 /\ x' = x + 1 /\ y' = x
A == x' = x
P == [][A \cdot (x' = y + 1)]_vars",
            cfg: "PROPERTY P",
            exit: 75,
            counts: Some((2, 2)),
            depth: 0,
            trace: &["0 0", "1 0"],
        },
        Case {
            name: "PropPartReadOk",
            state: XY,
            defs: r"Next == x < 3 /\ x' = x + 1 /\ y' = x
A == x' = x
P == [][A \cdot (x' = x + 1)]_vars",
            cfg: "PROPERTY P",
            exit: 0,
            counts: Some((4, 4)),
            depth: 4,
            trace: &[],
        },
        Case {
            name: "AcBool",
            state: XY,
            defs: r"A == x' = x + 1 /\ y' = y
B == x' = 2 * x /\ y' = y + 1
Next == x < 3 /\ x' = x + 1 /\ y' = x
AC == (A \cdot A) \/ x' = x + 1",
            cfg: "ACTION_CONSTRAINT AC",
            exit: 0,
            counts: Some((4, 4)),
            depth: 4,
            trace: &[],
        },
        Case {
            name: "NextBool",
            state: XY,
            defs: r"A == x' = x + 1 /\ y' = y
B == x' = 2 * x /\ y' = y + 1
Next == x < 9 /\ x' = x + 1 /\ y' = y /\ ((x' = x + 1 /\ y' = 0) \cdot (x' = x))",
            cfg: "",
            exit: 0,
            counts: Some((10, 10)),
            depth: 10,
            trace: &[],
        },
        Case {
            name: "NextBoolNot",
            state: XY,
            defs: r"A == x' = x + 1 /\ y' = y
B == x' = 2 * x /\ y' = y + 1
Next == x < 3 /\ x' = x + 1 /\ y' = y /\ ~((x' = x + 1 /\ y' = 0) \cdot (x' = x + 1))",
            cfg: "",
            exit: 0,
            counts: Some((4, 4)),
            depth: 4,
            trace: &[],
        },
        Case {
            name: "NextForallBool",
            state: XY,
            defs: r"Next == x < 3 /\ x' = x + 1 /\ y' = y /\ \A i \in 1..2 : ((x' = x + 1 /\ y' = y) \cdot (x' = x))",
            cfg: "",
            exit: 0,
            counts: Some((4, 4)),
            depth: 4,
            trace: &[],
        },
    ]);
}

/// Constraints and properties see the step from the state Next started from, never a state A built
#[test]
fn constraints_and_properties_judge_the_outer_step() {
    answers(&[
        Case {
            name: "AcOuter",
            state: XY,
            defs: r"A == x' = x + 1 /\ y' = y
B == x' = 2 * x /\ y' = y + 1
Next == x < 20 /\ (A \cdot B)
AC == x' <= 4 * (x + 1) /\ y' = y + 1 /\ x < 5",
            cfg: "ACTION_CONSTRAINT AC",
            exit: 0,
            counts: Some((7, 3)),
            depth: 3,
            trace: &[],
        },
        Case {
            name: "AcProp",
            state: XY,
            defs: r"A == x' = x + 1 /\ y' = y
B == x' = 2 * x /\ y' = y + 1
Next == x < 9 /\ (A \cdot B)
AC == x < 5
P == [][y' = y + 1]_vars
C == x < 12",
            cfg: "ACTION_CONSTRAINT AC\nCONSTRAINT C\nPROPERTY P",
            exit: 0,
            counts: Some((7, 3)),
            depth: 3,
            trace: &[],
        },
        Case {
            name: "AcPropBad",
            state: XY,
            defs: r"A == x' = x + 1 /\ y' = y
B == x' = 2 * x /\ y' = y + 1
Next == x < 9 /\ (A \cdot B)
AC == x < 5
P == [][x' < 12]_vars
C == x < 12",
            cfg: "ACTION_CONSTRAINT AC\nCONSTRAINT C\nPROPERTY P",
            exit: 13,
            counts: Some((7, 3)),
            depth: 0,
            trace: &["0 0", "2 1", "6 2", "14 3"],
        },
        Case {
            name: "AcNest",
            state: XY,
            defs: r"A == x' = x + 1 /\ y' = y
B == x' = 2 * x /\ y' = y + 1
Next == x < 5 /\ (A \cdot (B \cdot A))
AC == x' > x",
            cfg: "ACTION_CONSTRAINT AC",
            exit: 0,
            counts: Some((5, 3)),
            depth: 3,
            trace: &[],
        },
        Case {
            name: "AcNestL",
            state: XY,
            defs: r"A == x' = x + 1 /\ y' = y
B == x' = 2 * x /\ y' = y + 1
Next == x < 5 /\ ((A \cdot B) \cdot A)
AC == x' > x",
            cfg: "ACTION_CONSTRAINT AC",
            exit: 0,
            counts: Some((5, 3)),
            depth: 3,
            trace: &[],
        },
    ]);
}

/// `WF` and `SF` of a composition, and ENABLED of one in a temporal formula
#[test]
fn fairness_over_a_composition_searches_it() {
    answers(&[
        Case {
            name: "WfUS",
            state: XY,
            defs: r"U == x < 3 /\ x' = x + 1 /\ y' = y
S == x' = x /\ y' = y
U0 == x' = x + 1 /\ y' = y
Next == U
Spec == Init /\ [][Next]_vars /\ WF_vars(U \cdot S)
L == <>(x = 3)",
            cfg: "SPECIFICATION Spec\nPROPERTY L",
            exit: 13,
            counts: Some((4, 4)),
            depth: 4,
            trace: &["0 0", "1 0", "2 0"],
        },
        Case {
            name: "WfSU",
            state: XY,
            defs: r"U == x < 3 /\ x' = x + 1 /\ y' = y
S == x' = x /\ y' = y
U0 == x' = x + 1 /\ y' = y
Next == U
Spec == Init /\ [][Next]_vars /\ WF_vars(S \cdot U)
L == <>(x = 3)",
            cfg: "SPECIFICATION Spec\nPROPERTY L",
            exit: 0,
            counts: Some((4, 4)),
            depth: 4,
            trace: &[],
        },
        Case {
            name: "WfUU",
            state: XY,
            defs: r"U == x < 3 /\ x' = x + 1 /\ y' = y
S == x' = x /\ y' = y
U0 == x' = x + 1 /\ y' = y
Next == U
Spec == Init /\ [][Next]_vars /\ WF_vars(U \cdot U)
L == <>(x = 3)",
            cfg: "SPECIFICATION Spec\nPROPERTY L",
            exit: 13,
            counts: Some((4, 4)),
            depth: 4,
            trace: &["0 0", "1 0", "2 0"],
        },
        Case {
            name: "SfSU",
            state: XY,
            defs: r"U == x < 3 /\ x' = x + 1 /\ y' = y
S == x' = x /\ y' = y
U0 == x' = x + 1 /\ y' = y
Next == U
Spec == Init /\ [][Next]_vars /\ SF_vars(S \cdot U)
L == <>(x = 3)",
            cfg: "SPECIFICATION Spec\nPROPERTY L",
            exit: 0,
            counts: Some((4, 4)),
            depth: 4,
            trace: &[],
        },
        Case {
            name: "WfNest",
            state: XY,
            defs: r"U == x < 3 /\ x' = x + 1 /\ y' = y
S == x' = x /\ y' = y
U0 == x' = x + 1 /\ y' = y
Next == U
Spec == Init /\ [][Next]_vars /\ WF_vars(S \cdot (S \cdot U))
L == <>(x = 3)",
            cfg: "SPECIFICATION Spec\nPROPERTY L",
            exit: 0,
            counts: Some((4, 4)),
            depth: 4,
            trace: &[],
        },
        Case {
            name: "WfComposedNext",
            state: XY,
            defs: r"U == x < 3 /\ x' = x + 1 /\ y' = y
S == x' = x /\ y' = y
U0 == x' = x + 1 /\ y' = y
Next == S \cdot U
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
L == <>(x = 3)",
            cfg: "SPECIFICATION Spec\nPROPERTY L",
            exit: 0,
            counts: Some((8, 4)),
            depth: 4,
            trace: &[],
        },
        Case {
            name: "LtEnabled",
            state: XY,
            defs: r"U == x < 3 /\ x' = x + 1 /\ y' = y
S == x' = x /\ y' = y
U0 == x' = x + 1 /\ y' = y
Next == U
Spec == Init /\ [][Next]_vars
L == [](ENABLED (S \cdot U) => x < 3)
M == <>(ENABLED (S \cdot U))",
            cfg: "SPECIFICATION Spec\nPROPERTY L\nPROPERTY M",
            exit: 0,
            counts: Some((4, 4)),
            depth: 4,
            trace: &[],
        },
        Case {
            name: "LtAngle",
            state: XY,
            defs: r"U == x < 3 /\ x' = x + 1 /\ y' = y
S == x' = x /\ y' = y
U0 == x' = x + 1 /\ y' = y
Next == U
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
L == []<><<S \cdot U>>_vars",
            cfg: "SPECIFICATION Spec\nPROPERTY L",
            exit: 13,
            counts: Some((4, 4)),
            depth: 4,
            trace: &["0 0", "1 0", "2 0", "3 0"],
        },
        Case {
            name: "DynWf",
            state: XY,
            defs: r"D == \E i \in 0..x : x' = i /\ y' = y
U == x < 3 /\ x' = x + 1 /\ y' = y
Next == U
Spec == Init /\ [][Next]_vars /\ WF_vars(D \cdot U)
L == <>(x = 3)",
            cfg: "SPECIFICATION Spec\nPROPERTY L",
            exit: 0,
            counts: Some((4, 4)),
            depth: 4,
            trace: &[],
        },
    ]);
}

/// A chooses from a set that depends on the state, so nothing bounds its states before the run
#[test]
fn the_first_action_may_range_over_a_set_known_at_run_time() {
    answers(&[
        Case {
            name: "NextDynA",
            state: XY,
            defs: r"Next == x < 3 /\ ((\E i \in 1..(x+1) : x' = i /\ y' = y) \cdot (x' = x + 1 /\ y' = y))",
            cfg: "",
            exit: 0,
            counts: Some((9, 4)),
            depth: 3,
            trace: &[],
        },
        Case {
            name: "DynBoth",
            state: XY,
            defs: r"Next == x < 3 /\ ((\E i \in 0..x : x' = i + 1 /\ y' = i) \cdot (\E i \in y..x : x' = i + 1 /\ y' = i))",
            cfg: "",
            exit: 0,
            counts: Some((19, 5)),
            depth: 3,
            trace: &[],
        },
        Case {
            name: "DynIn",
            state: XY,
            defs: r"Next == x < 3 /\ ((x' \in 0..(x + 1) /\ y' = y) \cdot (x' = x + 1 /\ y' = x))",
            cfg: "",
            exit: 0,
            counts: Some((19, 5)),
            depth: 3,
            trace: &[],
        },
        Case {
            name: "DynTwo",
            state: XY,
            defs: r"Next == x < 3 /\ ((\E i, j \in 0..x : x' = i + j /\ y' = i) \cdot (x < 3 /\ x' = x + 1 /\ y' = y))",
            cfg: "",
            exit: 0,
            counts: Some((41, 7)),
            depth: 4,
            trace: &[],
        },
        Case {
            name: "DynErr",
            state: XY,
            defs: r"Next == x < 3 /\ ((\E i \in 0..x : x' = 1 \div (1 - i) /\ y' = i) \cdot (x' = x + 1 /\ y' = y))",
            cfg: "",
            exit: 255,
            counts: Some((3, 2)),
            depth: 0,
            trace: &["0 0", "2 0"],
        },
        Case {
            name: "DynProp",
            state: XY,
            defs: r"Next == x < 3 /\ x' = x + 1 /\ y' = y
P == [][(\E i \in 0..x : x' = i /\ y' = y) \cdot (x' = x + 1 /\ y' = y)]_vars",
            cfg: "PROPERTY P",
            exit: 0,
            counts: Some((4, 4)),
            depth: 4,
            trace: &[],
        },
        Case {
            name: "DynPropBad",
            state: XY,
            defs: r"Next == x < 3 /\ x' = x + 1 /\ y' = y
P == [][(\E i \in 1..x : x' = i - 1 /\ y' = y) \cdot (x' = x + 1 /\ y' = y)]_vars",
            cfg: "PROPERTY P",
            exit: 13,
            counts: Some((2, 2)),
            depth: 0,
            trace: &["0 0", "1 0"],
        },
        Case {
            name: "DynAngle",
            state: XY,
            defs: r"Next == x < 3 /\ ((\E i \in 0..x : x' = i /\ y' = y) \cdot <<x' \in {x, x + 1} /\ y' = y>>_x)",
            cfg: "",
            exit: 0,
            counts: Some((13, 4)),
            depth: 4,
            trace: &[],
        },
        Case {
            name: "DynNest",
            state: XY,
            defs: r"D == \E i \in 0..x : x' = i + 1 /\ y' = y
Next == x < 2 /\ ((D \cdot D) \cdot D)",
            cfg: "",
            exit: 0,
            counts: Some((27, 5)),
            depth: 3,
            trace: &[],
        },
        Case {
            name: "DynRest",
            state: XY,
            defs: r"Next == x < 3 /\ ((\E i \in 0..x : x' = i) \cdot (x' = x + 1)) /\ y' = x",
            cfg: "",
            exit: 0,
            counts: Some((13, 4)),
            depth: 4,
            trace: &[],
        },
        Case {
            name: "EnExistsDyn",
            state: XY,
            defs: r"Next == x < 3 /\ x' = x + 1 /\ y' = x
A == \E i \in 1..x : x' = x + i /\ y' = y
E == x > 0 => ENABLED (A \cdot (x = 4 /\ x' = 0 /\ y' = y))",
            cfg: "INVARIANT E",
            exit: 12,
            counts: Some((2, 2)),
            depth: 0,
            trace: &["0 0", "1 0"],
        },
    ]);
}

/// `Tool.getNextStates` looks the variable up and leaves it unassigned, where `Tool.enabled` evaluates
/// it, which is an error even for a variable already assigned
#[test]
fn unchanged_of_a_variable_the_first_action_left_unassigned() {
    answers(&[
        Case {
            name: "EnUnch",
            state: XY,
            defs: r"Next == x < 3 /\ x' = x + 1 /\ y' = x
A == x' = x + 1
E == ENABLED (A \cdot (UNCHANGED <<x, y>>))",
            cfg: "INVARIANT E",
            exit: 75,
            counts: Some((1, 1)),
            depth: 0,
            trace: &["0 0"],
        },
        Case {
            name: "UnchNextLate",
            state: XY,
            defs: r"Next == x < 3 /\ ((x' = x + 1) \cdot (UNCHANGED <<x, y>> /\ y' = 1))",
            cfg: "",
            exit: 0,
            counts: Some((7, 4)),
            depth: 4,
            trace: &[],
        },
        Case {
            name: "NullCmpSwap",
            state: r"VARIABLES x, y, z
vars == <<x, y, z>>
Init == x = 0 /\ y = 0 /\ z = 0",
            defs: r"Next == x < 3 /\ ((x' = x + 1) \cdot (UNCHANGED y /\ y' = 0 /\ x' = x /\ z' = 0))",
            cfg: "",
            exit: 0,
            counts: Some((7, 4)),
            depth: 4,
            trace: &[],
        },
        Case {
            name: "EnUnchPart",
            state: XY,
            defs: r"Next == x < 3 /\ x' = x + 1 /\ y' = x
A == x' = x + 1
E == ENABLED (A \cdot (x' = x /\ UNCHANGED y))",
            cfg: "INVARIANT E",
            exit: 75,
            counts: Some((1, 1)),
            depth: 0,
            trace: &["0 0"],
        },
        Case {
            name: "EnUnchAfter",
            state: XY,
            defs: r"Next == x < 3 /\ x' = x + 1 /\ y' = x
A == x' = x + 1
E == ENABLED (y' = 3 /\ (A \cdot (x' = x /\ UNCHANGED y)))",
            cfg: "INVARIANT E",
            exit: 12,
            counts: None,
            depth: 0,
            trace: &["0 0"],
        },
        Case {
            name: "EnUnchTwice",
            state: XY,
            defs: r"Next == x < 3 /\ x' = x + 1 /\ y' = x
E == ENABLED ((x' = x + 1) \cdot (x' = x /\ y' = 3 /\ UNCHANGED y))",
            cfg: "INVARIANT E",
            exit: 75,
            counts: Some((1, 1)),
            depth: 0,
            trace: &["0 0"],
        },
        Case {
            name: "UnchProp",
            state: XY,
            defs: r"Next == x < 3 /\ x' = x + 1 /\ y' = x
P == [][(x' = x + 1) \cdot (UNCHANGED <<x, y>>)]_vars",
            cfg: "PROPERTY P",
            exit: 75,
            counts: Some((2, 2)),
            depth: 0,
            trace: &["0 0", "1 0"],
        },
        Case {
            name: "UnchPropExpr",
            state: XY,
            defs: r"Next == x < 3 /\ x' = x + 1 /\ y' = x
P == [][(x' = x + 1) \cdot (UNCHANGED (x + y))]_vars",
            cfg: "PROPERTY P",
            exit: 75,
            counts: Some((2, 2)),
            depth: 0,
            trace: &["0 0", "1 0"],
        },
    ]);
}

/// The states A builds hold tuples, records, sets, functions and sequences
#[test]
fn a_composition_reads_values_inside_containers() {
    answers(&[
        Case {
            name: "TupNext",
            state: r"VARIABLES x, y, n
vars == <<x, y, n>>
Init == x = <<0, 0>> /\ y = 0 /\ n = 0",
            defs: r"A == x' = <<x[2], x[1] + 1>> /\ y' = y /\ n' = n
B == x' = <<x[1], x[2] + 1>> /\ y' = y + x[2] /\ n' = n + 1
Next == n < 2 /\ (A \cdot B)
C == y < 4",
            cfg: "CONSTRAINT C",
            exit: 0,
            counts: Some((5, 3)),
            depth: 3,
            trace: &[],
        },
        Case {
            name: "TupEn",
            state: r"VARIABLES x, y, n
vars == <<x, y, n>>
Init == x = <<0, 0>> /\ y = 0 /\ n = 0",
            defs: r"A0 == x' = <<x[2], x[1] + 1>> /\ y' = y /\ n' = n
A == x' = <<x[2], x[1] + 1>> /\ y' = y
B == x' = <<x[1], x[2] + 1>> /\ y' = y + x[2] /\ n' = n + 1
Next == A /\ n < 3 /\ n' = n + 1
E == ENABLED (A0 \cdot (B /\ y' < 2))",
            cfg: "INVARIANT E",
            exit: 12,
            counts: Some((3, 3)),
            depth: 0,
            trace: &["<<0,0>> 0 0", "<<0,1>> 0 1", "<<1,1>> 0 2"],
        },
        Case {
            name: "TupProp",
            state: r"VARIABLES x, y, n
vars == <<x, y, n>>
Init == x = <<0, 0>> /\ y = 0 /\ n = 0",
            defs: r"A == x' = <<x[2], x[1] + 1>> /\ y' = y /\ n' = n
B == x' = <<x[1], x[2] + 1>> /\ y' = y + x[2] /\ n' = n + 1
Next == n < 3 /\ (A \cdot B)
P == [][A \cdot B]_vars
AC == x' # x",
            cfg: "PROPERTY P\nACTION_CONSTRAINT AC",
            exit: 0,
            counts: Some((7, 4)),
            depth: 4,
            trace: &[],
        },
        Case {
            name: "TupSwap",
            state: r"VARIABLES x, y, n
vars == <<x, y, n>>
Init == x = <<0, 0>> /\ y = 0 /\ n = 0",
            defs: r"A == x' = <<x[2], x[1] + 1>> /\ y' = y /\ n' = n
B == x' = <<x[1], x[2] + 1>> /\ y' = y + x[2] /\ n' = n + 1
Next == n < 3 /\ (A \cdot B)
P == [][B \cdot A]_vars",
            cfg: "PROPERTY P",
            exit: 13,
            counts: Some((3, 2)),
            depth: 0,
            trace: &["<<0,0>> 0 0", "<<0,2>> 1 1"],
        },
        Case {
            name: "TupWf",
            state: r"VARIABLES x, y, n
vars == <<x, y, n>>
Init == x = <<0, 0>> /\ y = 0 /\ n = 0",
            defs: r"A == x' = <<x[2], x[1] + 1>> /\ y' = y /\ n' = n
B == x' = <<x[1], x[2] + 1>> /\ y' = y + x[2] /\ n' = n + 1
Next == n < 2 /\ (A \cdot B)
Spec == Init /\ [][Next]_vars /\ WF_vars(n < 2 /\ (A \cdot B))
L == <>(n = 2)",
            cfg: "SPECIFICATION Spec\nPROPERTY L",
            exit: 0,
            counts: Some((5, 3)),
            depth: 3,
            trace: &[],
        },
        Case {
            name: "RecNext",
            state: r"VARIABLES x, y, n
vars == <<x, y, n>>
Init == x = [a |-> 0, b |-> 0] /\ y = 0 /\ n = 0",
            defs: r"A == x' = [x EXCEPT !.a = @ + 1] /\ y' = y /\ n' = n
B == x' = [x EXCEPT !.b = x.a] /\ y' = x.a /\ n' = n + 1
Next == n < 2 /\ (A \cdot B)
C == y < 4",
            cfg: "CONSTRAINT C",
            exit: 0,
            counts: Some((5, 3)),
            depth: 3,
            trace: &[],
        },
        Case {
            name: "RecEn",
            state: r"VARIABLES x, y, n
vars == <<x, y, n>>
Init == x = [a |-> 0, b |-> 0] /\ y = 0 /\ n = 0",
            defs: r"A0 == x' = [x EXCEPT !.a = @ + 1] /\ y' = y /\ n' = n
A == x' = [x EXCEPT !.a = @ + 1] /\ y' = y
B == x' = [x EXCEPT !.b = x.a] /\ y' = x.a /\ n' = n + 1
Next == A /\ n < 3 /\ n' = n + 1
E == ENABLED (A0 \cdot (B /\ y' < 2))",
            cfg: "INVARIANT E",
            exit: 12,
            counts: Some((2, 2)),
            depth: 0,
            trace: &["[a|->0,b|->0] 0 0", "[a|->1,b|->0] 0 1"],
        },
        Case {
            name: "RecProp",
            state: r"VARIABLES x, y, n
vars == <<x, y, n>>
Init == x = [a |-> 0, b |-> 0] /\ y = 0 /\ n = 0",
            defs: r"A == x' = [x EXCEPT !.a = @ + 1] /\ y' = y /\ n' = n
B == x' = [x EXCEPT !.b = x.a] /\ y' = x.a /\ n' = n + 1
Next == n < 3 /\ (A \cdot B)
P == [][A \cdot B]_vars
AC == x' # x",
            cfg: "PROPERTY P\nACTION_CONSTRAINT AC",
            exit: 0,
            counts: Some((7, 4)),
            depth: 4,
            trace: &[],
        },
        Case {
            name: "RecSwap",
            state: r"VARIABLES x, y, n
vars == <<x, y, n>>
Init == x = [a |-> 0, b |-> 0] /\ y = 0 /\ n = 0",
            defs: r"A == x' = [x EXCEPT !.a = @ + 1] /\ y' = y /\ n' = n
B == x' = [x EXCEPT !.b = x.a] /\ y' = x.a /\ n' = n + 1
Next == n < 3 /\ (A \cdot B)
P == [][B \cdot A]_vars",
            cfg: "PROPERTY P",
            exit: 13,
            counts: Some((3, 2)),
            depth: 0,
            trace: &["[a|->0,b|->0] 0 0", "[a|->1,b|->1] 1 1"],
        },
        Case {
            name: "RecWf",
            state: r"VARIABLES x, y, n
vars == <<x, y, n>>
Init == x = [a |-> 0, b |-> 0] /\ y = 0 /\ n = 0",
            defs: r"A == x' = [x EXCEPT !.a = @ + 1] /\ y' = y /\ n' = n
B == x' = [x EXCEPT !.b = x.a] /\ y' = x.a /\ n' = n + 1
Next == n < 2 /\ (A \cdot B)
Spec == Init /\ [][Next]_vars /\ WF_vars(n < 2 /\ (A \cdot B))
L == <>(n = 2)",
            cfg: "SPECIFICATION Spec\nPROPERTY L",
            exit: 0,
            counts: Some((5, 3)),
            depth: 3,
            trace: &[],
        },
        Case {
            name: "SetNext",
            state: r"VARIABLES x, y, n
vars == <<x, y, n>>
Init == x = {} /\ y = 0 /\ n = 0",
            defs: r"A == x' = x \cup {Cardinality(x)} /\ y' = y /\ n' = n
B == x' = x \cup {y + 1} /\ y' = Cardinality(x) /\ n' = n + 1
Next == n < 2 /\ (A \cdot B)
C == y < 4",
            cfg: "CONSTRAINT C",
            exit: 0,
            counts: Some((5, 3)),
            depth: 3,
            trace: &[],
        },
        Case {
            name: "SetEn",
            state: r"VARIABLES x, y, n
vars == <<x, y, n>>
Init == x = {} /\ y = 0 /\ n = 0",
            defs: r"A0 == x' = x \cup {Cardinality(x)} /\ y' = y /\ n' = n
A == x' = x \cup {Cardinality(x)} /\ y' = y
B == x' = x \cup {y + 1} /\ y' = Cardinality(x) /\ n' = n + 1
Next == A /\ n < 3 /\ n' = n + 1
E == ENABLED (A0 \cdot (B /\ y' < 2))",
            cfg: "INVARIANT E",
            exit: 12,
            counts: Some((2, 2)),
            depth: 0,
            trace: &["{} 0 0", "{0} 0 1"],
        },
        Case {
            name: "SetProp",
            state: r"VARIABLES x, y, n
vars == <<x, y, n>>
Init == x = {} /\ y = 0 /\ n = 0",
            defs: r"A == x' = x \cup {Cardinality(x)} /\ y' = y /\ n' = n
B == x' = x \cup {y + 1} /\ y' = Cardinality(x) /\ n' = n + 1
Next == n < 3 /\ (A \cdot B)
P == [][A \cdot B]_vars
AC == x' # x",
            cfg: "PROPERTY P\nACTION_CONSTRAINT AC",
            exit: 0,
            counts: Some((7, 4)),
            depth: 4,
            trace: &[],
        },
        Case {
            name: "SetSwap",
            state: r"VARIABLES x, y, n
vars == <<x, y, n>>
Init == x = {} /\ y = 0 /\ n = 0",
            defs: r"A == x' = x \cup {Cardinality(x)} /\ y' = y /\ n' = n
B == x' = x \cup {y + 1} /\ y' = Cardinality(x) /\ n' = n + 1
Next == n < 3 /\ (A \cdot B)
P == [][B \cdot A]_vars",
            cfg: "PROPERTY P",
            exit: 13,
            counts: Some((3, 2)),
            depth: 0,
            trace: &["{} 0 0", "{0,1} 1 1"],
        },
        Case {
            name: "SetWf",
            state: r"VARIABLES x, y, n
vars == <<x, y, n>>
Init == x = {} /\ y = 0 /\ n = 0",
            defs: r"A == x' = x \cup {Cardinality(x)} /\ y' = y /\ n' = n
B == x' = x \cup {y + 1} /\ y' = Cardinality(x) /\ n' = n + 1
Next == n < 2 /\ (A \cdot B)
Spec == Init /\ [][Next]_vars /\ WF_vars(n < 2 /\ (A \cdot B))
L == <>(n = 2)",
            cfg: "SPECIFICATION Spec\nPROPERTY L",
            exit: 0,
            counts: Some((5, 3)),
            depth: 3,
            trace: &[],
        },
        Case {
            name: "FunNext",
            state: r"VARIABLES x, y, n
vars == <<x, y, n>>
Init == x = [i \in 1..2 |-> 0] /\ y = 0 /\ n = 0",
            defs: r"A == x' = [x EXCEPT ![1] = @ + 1] /\ y' = y /\ n' = n
B == x' = [i \in 1..2 |-> x[3 - i]] /\ y' = x[1] /\ n' = n + 1
Next == n < 2 /\ (A \cdot B)
C == y < 4",
            cfg: "CONSTRAINT C",
            exit: 0,
            counts: Some((5, 3)),
            depth: 3,
            trace: &[],
        },
        Case {
            name: "FunEn",
            state: r"VARIABLES x, y, n
vars == <<x, y, n>>
Init == x = [i \in 1..2 |-> 0] /\ y = 0 /\ n = 0",
            defs: r"A0 == x' = [x EXCEPT ![1] = @ + 1] /\ y' = y /\ n' = n
A == x' = [x EXCEPT ![1] = @ + 1] /\ y' = y
B == x' = [i \in 1..2 |-> x[3 - i]] /\ y' = x[1] /\ n' = n + 1
Next == A /\ n < 3 /\ n' = n + 1
E == ENABLED (A0 \cdot (B /\ y' < 2))",
            cfg: "INVARIANT E",
            exit: 12,
            counts: Some((2, 2)),
            depth: 0,
            trace: &["<<0,0>> 0 0", "<<1,0>> 0 1"],
        },
        Case {
            name: "FunProp",
            state: r"VARIABLES x, y, n
vars == <<x, y, n>>
Init == x = [i \in 1..2 |-> 0] /\ y = 0 /\ n = 0",
            defs: r"A == x' = [x EXCEPT ![1] = @ + 1] /\ y' = y /\ n' = n
B == x' = [i \in 1..2 |-> x[3 - i]] /\ y' = x[1] /\ n' = n + 1
Next == n < 3 /\ (A \cdot B)
P == [][A \cdot B]_vars
AC == x' # x",
            cfg: "PROPERTY P\nACTION_CONSTRAINT AC",
            exit: 0,
            counts: Some((7, 4)),
            depth: 4,
            trace: &[],
        },
        Case {
            name: "FunSwap",
            state: r"VARIABLES x, y, n
vars == <<x, y, n>>
Init == x = [i \in 1..2 |-> 0] /\ y = 0 /\ n = 0",
            defs: r"A == x' = [x EXCEPT ![1] = @ + 1] /\ y' = y /\ n' = n
B == x' = [i \in 1..2 |-> x[3 - i]] /\ y' = x[1] /\ n' = n + 1
Next == n < 3 /\ (A \cdot B)
P == [][B \cdot A]_vars",
            cfg: "PROPERTY P",
            exit: 13,
            counts: Some((3, 2)),
            depth: 0,
            trace: &["<<0,0>> 0 0", "<<0,1>> 1 1"],
        },
        Case {
            name: "FunWf",
            state: r"VARIABLES x, y, n
vars == <<x, y, n>>
Init == x = [i \in 1..2 |-> 0] /\ y = 0 /\ n = 0",
            defs: r"A == x' = [x EXCEPT ![1] = @ + 1] /\ y' = y /\ n' = n
B == x' = [i \in 1..2 |-> x[3 - i]] /\ y' = x[1] /\ n' = n + 1
Next == n < 2 /\ (A \cdot B)
Spec == Init /\ [][Next]_vars /\ WF_vars(n < 2 /\ (A \cdot B))
L == <>(n = 2)",
            cfg: "SPECIFICATION Spec\nPROPERTY L",
            exit: 0,
            counts: Some((5, 3)),
            depth: 3,
            trace: &[],
        },
        Case {
            name: "MemNext",
            state: r"VARIABLES x, y, n
vars == <<x, y, n>>
Init == x = [i \in 1..2 |-> 0] /\ y = 0 /\ n = 0",
            defs: r"A == (\E i \in DOMAIN x : x' = [x EXCEPT ![i] = (@ + 1) % 3]) /\ y' = y /\ n' = n
B == (\E i \in DOMAIN x : x[i] = 1 /\ x' = [x EXCEPT ![i] = 0]) /\ y' = x[1] /\ n' = n + 1
Next == n < 2 /\ (A \cdot B)
C == y < 4",
            cfg: "CONSTRAINT C",
            exit: 0,
            counts: Some((13, 5)),
            depth: 3,
            trace: &[],
        },
        Case {
            name: "MemEn",
            state: r"VARIABLES x, y, n
vars == <<x, y, n>>
Init == x = [i \in 1..2 |-> 0] /\ y = 0 /\ n = 0",
            defs: r"A0 == (\E i \in DOMAIN x : x' = [x EXCEPT ![i] = (@ + 1) % 3]) /\ y' = y /\ n' = n
A == (\E i \in DOMAIN x : x' = [x EXCEPT ![i] = (@ + 1) % 3]) /\ y' = y
B == (\E i \in DOMAIN x : x[i] = 1 /\ x' = [x EXCEPT ![i] = 0]) /\ y' = x[1] /\ n' = n + 1
Next == A /\ n < 3 /\ n' = n + 1
E == ENABLED (A0 \cdot (B /\ y' < 2))",
            cfg: "INVARIANT E",
            exit: 12,
            counts: Some((4, 4)),
            depth: 0,
            trace: &["<<0,0>> 0 0", "<<1,0>> 0 1", "<<2,0>> 0 2"],
        },
        Case {
            name: "MemProp",
            state: r"VARIABLES x, y, n
vars == <<x, y, n>>
Init == x = [i \in 1..2 |-> 0] /\ y = 0 /\ n = 0",
            defs: r"A == (\E i \in DOMAIN x : x' = [x EXCEPT ![i] = (@ + 1) % 3]) /\ y' = y /\ n' = n
B == (\E i \in DOMAIN x : x[i] = 1 /\ x' = [x EXCEPT ![i] = 0]) /\ y' = x[1] /\ n' = n + 1
Next == n < 3 /\ (A \cdot B)
P == [][A \cdot B]_vars
AC == x' # x",
            cfg: "PROPERTY P\nACTION_CONSTRAINT AC",
            exit: 0,
            counts: Some((5, 1)),
            depth: 1,
            trace: &[],
        },
        Case {
            name: "MemSwap",
            state: r"VARIABLES x, y, n
vars == <<x, y, n>>
Init == x = [i \in 1..2 |-> 0] /\ y = 0 /\ n = 0",
            defs: r"A == (\E i \in DOMAIN x : x' = [x EXCEPT ![i] = (@ + 1) % 3]) /\ y' = y /\ n' = n
B == (\E i \in DOMAIN x : x[i] = 1 /\ x' = [x EXCEPT ![i] = 0]) /\ y' = x[1] /\ n' = n + 1
Next == n < 3 /\ (A \cdot B)
P == [][B \cdot A]_vars",
            cfg: "PROPERTY P",
            exit: 13,
            counts: Some((4, 2)),
            depth: 0,
            trace: &["<<0,0>> 0 0", "<<0,0>> 1 1"],
        },
        Case {
            name: "MemWf",
            state: r"VARIABLES x, y, n
vars == <<x, y, n>>
Init == x = [i \in 1..2 |-> 0] /\ y = 0 /\ n = 0",
            defs: r"A == (\E i \in DOMAIN x : x' = [x EXCEPT ![i] = (@ + 1) % 3]) /\ y' = y /\ n' = n
B == (\E i \in DOMAIN x : x[i] = 1 /\ x' = [x EXCEPT ![i] = 0]) /\ y' = x[1] /\ n' = n + 1
Next == n < 2 /\ (A \cdot B)
Spec == Init /\ [][Next]_vars /\ WF_vars(n < 2 /\ (A \cdot B))
L == <>(n = 2)",
            cfg: "SPECIFICATION Spec\nPROPERTY L",
            exit: 0,
            counts: Some((13, 5)),
            depth: 3,
            trace: &[],
        },
        Case {
            name: "SeqNext",
            state: r"VARIABLES x, y, n
vars == <<x, y, n>>
Init == x = <<>> /\ y = 0 /\ n = 0",
            defs: r"A == x' = Append(x, y) /\ y' = y + 1 /\ n' = n
B == x' = Append(x, Len(x)) /\ y' = y /\ n' = n + 1
Next == n < 2 /\ (A \cdot B)
C == y < 4",
            cfg: "CONSTRAINT C",
            exit: 0,
            counts: Some((5, 3)),
            depth: 3,
            trace: &[],
        },
        Case {
            name: "SeqEn",
            state: r"VARIABLES x, y, n
vars == <<x, y, n>>
Init == x = <<>> /\ y = 0 /\ n = 0",
            defs: r"A0 == x' = Append(x, y) /\ y' = y + 1 /\ n' = n
A == x' = Append(x, y) /\ y' = y + 1
B == x' = Append(x, Len(x)) /\ y' = y /\ n' = n + 1
Next == A /\ n < 3 /\ n' = n + 1
E == ENABLED (A0 \cdot (B /\ y' < 2))",
            cfg: "INVARIANT E",
            exit: 12,
            counts: Some((2, 2)),
            depth: 0,
            trace: &["<<>> 0 0", "<<0>> 1 1"],
        },
        Case {
            name: "SeqProp",
            state: r"VARIABLES x, y, n
vars == <<x, y, n>>
Init == x = <<>> /\ y = 0 /\ n = 0",
            defs: r"A == x' = Append(x, y) /\ y' = y + 1 /\ n' = n
B == x' = Append(x, Len(x)) /\ y' = y /\ n' = n + 1
Next == n < 3 /\ (A \cdot B)
P == [][A \cdot B]_vars
AC == x' # x",
            cfg: "PROPERTY P\nACTION_CONSTRAINT AC",
            exit: 0,
            counts: Some((7, 4)),
            depth: 4,
            trace: &[],
        },
        Case {
            name: "SeqSwap",
            state: r"VARIABLES x, y, n
vars == <<x, y, n>>
Init == x = <<>> /\ y = 0 /\ n = 0",
            defs: r"A == x' = Append(x, y) /\ y' = y + 1 /\ n' = n
B == x' = Append(x, Len(x)) /\ y' = y /\ n' = n + 1
Next == n < 3 /\ (A \cdot B)
P == [][B \cdot A]_vars",
            cfg: "PROPERTY P",
            exit: 13,
            counts: Some((3, 2)),
            depth: 0,
            trace: &["<<>> 0 0", "<<0,1>> 1 1"],
        },
        Case {
            name: "SeqWf",
            state: r"VARIABLES x, y, n
vars == <<x, y, n>>
Init == x = <<>> /\ y = 0 /\ n = 0",
            defs: r"A == x' = Append(x, y) /\ y' = y + 1 /\ n' = n
B == x' = Append(x, Len(x)) /\ y' = y /\ n' = n + 1
Next == n < 2 /\ (A \cdot B)
Spec == Init /\ [][Next]_vars /\ WF_vars(n < 2 /\ (A \cdot B))
L == <>(n = 2)",
            cfg: "SPECIFICATION Spec\nPROPERTY L",
            exit: 0,
            counts: Some((5, 3)),
            depth: 3,
            trace: &[],
        },
    ]);
}

/// Each permuted state composes as the state TLC reached
#[test]
fn a_composition_under_symmetry() {
    answers(&[
        Case {
            name: "SymNext",
            state: r"CONSTANT P
Sym == Permutations(P)
VARIABLES x, y
vars == <<x, y>>
Init == x = {} /\ y = 0",
            defs: r"A == \E p \in P : p \notin x /\ x' = x \cup {p} /\ y' = y
B == \E p \in x : x' = x \ {p} /\ y' = (y + 1) % 2
Next == (A \cdot A) \/ B",
            cfg: "CONSTANT P = {p1, p2, p3}\nSYMMETRY Sym",
            exit: 0,
            counts: Some((21, 4)),
            depth: 4,
            trace: &[],
        },
        Case {
            name: "SymEn",
            state: r"CONSTANT P
Sym == Permutations(P)
VARIABLES x, y
vars == <<x, y>>
Init == x = {} /\ y = 0",
            defs: r"A == \E p \in P : p \notin x /\ x' = x \cup {p} /\ y' = y
B == \E p \in x : x' = x \ {p} /\ y' = (y + 1) % 2
Next == A \/ B
E == Cardinality(x) < 3 => ENABLED (A \cdot B)",
            cfg: "CONSTANT P = {p1, p2, p3}\nSYMMETRY Sym\nINVARIANT E",
            exit: 0,
            counts: Some((25, 8)),
            depth: 6,
            trace: &[],
        },
        Case {
            name: "SymEnBad",
            state: r"CONSTANT P
Sym == Permutations(P)
VARIABLES x, y
vars == <<x, y>>
Init == x = {} /\ y = 0",
            defs: r"A == \E p \in P : p \notin x /\ x' = x \cup {p} /\ y' = y
B == \E p \in x : x' = x \ {p} /\ y' = (y + 1) % 2
Next == A \/ B
E == ENABLED (A \cdot A)",
            cfg: "CONSTANT P = {p1, p2, p3}\nSYMMETRY Sym\nINVARIANT E",
            exit: 12,
            counts: Some((5, 3)),
            depth: 0,
            trace: &["{} 0", "{p1} 0", "{p1,p2} 0"],
        },
        Case {
            name: "SymProp",
            state: r"CONSTANT P
Sym == Permutations(P)
VARIABLES x, y
vars == <<x, y>>
Init == x = {} /\ y = 0",
            defs: r"A == \E p \in P : p \notin x /\ x' = x \cup {p} /\ y' = y
B == \E p \in x : x' = x \ {p} /\ y' = (y + 1) % 2
Next == A \cdot B
Q == [][A \cdot B]_vars",
            cfg: "CONSTANT P = {p1, p2, p3}\nSYMMETRY Sym\nPROPERTY Q",
            exit: 0,
            counts: Some((13, 2)),
            depth: 2,
            trace: &[],
        },
    ]);
}

/// TLC walks the conjuncts after a composition with each operand, from the state that operand
/// starts in, so they read the state between
#[test]
fn the_conjuncts_after_a_composition_follow_both_operands() {
    answers(&[
        Case {
            name: "Follow1",
            state: XY,
            defs: r"Next == x < 3 /\ ((CASE x = 0 -> x' = 1 [] x > 0 -> x' = x + 1) \cdot (x' = x)) /\ y' = x",
            cfg: "",
            exit: 0,
            counts: Some((7, 4)),
            depth: 4,
            trace: &[],
        },
        Case {
            name: "Follow2",
            state: XY,
            defs: r"Next == x < 3 /\ ((x' = x + 1) \cdot (IF x = 1 THEN x' = 2 ELSE x' = x + 1)) /\ y' = x",
            cfg: "",
            exit: 0,
            counts: Some((5, 3)),
            depth: 3,
            trace: &[],
        },
        Case {
            name: "Follow3",
            state: XY,
            defs: r"Next == x < 3 /\ ((x' \in {x, x + 1}) \cdot (x' = x)) /\ y' = x",
            cfg: "",
            exit: 0,
            counts: Some((13, 4)),
            depth: 4,
            trace: &[],
        },
        Case {
            name: "Follow4",
            state: XY,
            defs: r"Next == x < 3 /\ ((x' \in {x, x + 1}) \cdot (x' = x + 1)) /\ y' = x",
            cfg: "",
            exit: 0,
            counts: Some((13, 5)),
            depth: 3,
            trace: &[],
        },
        Case {
            name: "Follow5",
            state: XY,
            defs: r"Next == x < 3 /\ ((x' = x + 1) \cdot (x' = x + 1)) /\ y' = x",
            cfg: "",
            exit: 0,
            counts: Some((5, 3)),
            depth: 3,
            trace: &[],
        },
        Case {
            name: "Follow6",
            state: XY,
            defs: r"Next == x < 3 /\ ((x' = x + 1) \cdot (x' = y)) /\ y' = x + 1",
            cfg: "",
            exit: 0,
            counts: Some((7, 4)),
            depth: 4,
            trace: &[],
        },
        Case {
            name: "Follow7",
            state: XY,
            defs: r"Next == x < 3 /\ ((x' = x + 1 \/ x' = x + 2) \cdot ((x' = x + 1) \cdot (x' = x + 1))) /\ y' = <<x>>",
            cfg: "",
            exit: 0,
            counts: Some((5, 3)),
            depth: 2,
            trace: &[],
        },
        Case {
            name: "Follow8",
            state: XY,
            defs: r"Next == x < 3 /\ (((x' = x + 1) \cdot (x' = x + 1)) \/ x' = x + 1) /\ y' = {x}",
            cfg: "",
            exit: 0,
            counts: Some((10, 5)),
            depth: 3,
            trace: &[],
        },
        Case {
            name: "Follow9",
            state: XY,
            defs: r"A == (x' = x + 1) \cdot (x' = x + 1)
Next == x < 3 /\ A /\ y' = [a |-> x]",
            cfg: "",
            exit: 0,
            counts: Some((5, 3)),
            depth: 3,
            trace: &[],
        },
        Case {
            name: "Follow10",
            state: XY,
            defs: r"Next == x < 3 /\ (\E i \in 1..2 : (x' = x + i) \cdot (x' = x + 1)) /\ y' = x",
            cfg: "",
            exit: 0,
            counts: Some((9, 5)),
            depth: 3,
            trace: &[],
        },
        Case {
            name: "Follow11",
            state: XY,
            defs: r"Next == x < 3 /\ (((x' = x + 1) \cdot (x' = x + 1)) \cdot (x' = x + 1)) /\ y' = x",
            cfg: "",
            exit: 0,
            counts: Some((3, 2)),
            depth: 2,
            trace: &[],
        },
        Case {
            name: "Follow12",
            state: XY,
            defs: r"Next == x < 3 /\ (IF y = 0 THEN (x' = x + 1) \cdot (x' = x + 1) ELSE x' = x + 1) /\ y' = x",
            cfg: "",
            exit: 0,
            counts: Some((4, 3)),
            depth: 3,
            trace: &[],
        },
        Case {
            name: "Follow13",
            state: XY,
            defs: r"Next == x < 3 /\ (LET z == x + 1 IN (x' = z) \cdot (x' = z)) /\ y' = x",
            cfg: "",
            exit: 0,
            counts: Some((5, 3)),
            depth: 3,
            trace: &[],
        },
        Case {
            name: "Follow14",
            state: XY,
            defs: r"Next == x < 3 /\ ((x' = x + 1) \cdot (x' = x + 1)) /\ x < 2 /\ y' = x",
            cfg: "",
            exit: 0,
            counts: Some((3, 2)),
            depth: 2,
            trace: &[],
        },
        Case {
            name: "Follow15",
            state: XY,
            defs: r"Next == x < 3 /\ ((x' = x + 1) \cdot (y' = x + 1)) /\ x' = x + 1",
            cfg: "",
            exit: 0,
            counts: Some((5, 3)),
            depth: 3,
            trace: &[],
        },
        Case {
            name: "Follow16",
            state: XY,
            defs: r"Next == x < 3 /\ ((x' = x + 1) \cdot (x' = x + 1)) /\ ((y' = x + 1) \cdot (y' = x + y))",
            cfg: "",
            exit: 0,
            counts: Some((5, 3)),
            depth: 3,
            trace: &[],
        },
        Case {
            name: "Follow17",
            state: XY,
            defs: r"Next == x < 3 /\ (\A i \in 1..2 : (x' = x + 1) \cdot (x' = x + 1)) /\ y' = x",
            cfg: "",
            exit: 0,
            counts: Some((1, 1)),
            depth: 1,
            trace: &[],
        },
        Case {
            name: "Follow18",
            state: XY,
            defs: r"Next == x < 3 /\ y' = x /\ ((x' = x + 1) \cdot (x' = x + 1))",
            cfg: "",
            exit: 0,
            counts: Some((5, 3)),
            depth: 3,
            trace: &[],
        },
        Case {
            name: "Follow19",
            state: XY,
            defs: r"Next == x < 3 /\ ((x' = x + 1) \cdot (x' = x + 1)) /\ UNCHANGED y",
            cfg: "",
            exit: 0,
            counts: Some((5, 3)),
            depth: 3,
            trace: &[],
        },
        Case {
            name: "Follow20",
            state: XY,
            defs: r"Next == x < 3 /\ ((x' = x + 1) \cdot (x' = x + 1)) /\ y' = x
Live == <>(x > 2)
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)",
            cfg: "SPECIFICATION Spec\nPROPERTY Live",
            exit: 255,
            counts: Some((3, 2)),
            depth: 0,
            trace: &["0 0"],
        },
        Case {
            name: "Follow21",
            state: XY,
            defs: r"Next == x < 3 /\ ((x' = x + 1) \cdot (x' = x + 1)) /\ y' = x
E == ENABLED Next",
            cfg: "INVARIANT E",
            exit: 12,
            counts: Some((5, 3)),
            depth: 0,
            trace: &["0 0", "2 1", "4 3"],
        },
        Case {
            name: "Follow22",
            state: XY,
            defs: r"Next == x < 3 /\ [((x' = x + 1) \cdot (x' = x + 1)) /\ y' = x]_vars",
            cfg: "",
            exit: 0,
            counts: Some((7, 3)),
            depth: 3,
            trace: &[],
        },
        Case {
            name: "Follow23",
            state: XY,
            defs: r"Next == ((x' = x + 1) \cdot (x' = x + 1)) /\ x' < 6 /\ y' = x",
            cfg: "",
            exit: 0,
            counts: Some((6, 3)),
            depth: 3,
            trace: &[],
        },
    ]);
}

/// Each way to write the set an operand ranges over, in Next, under ENABLED and in a PROPERTY
#[test]
fn a_set_is_read_in_the_state_between() {
    answers(&[
        Case {
            name: "FEnumN",
            state: r"VARIABLES x, y
vars == <<x, y>>
Init == x = {} /\ y = 0",
            defs: r"A == x' = {3, 1, 2} /\ y' = y
B == \E i \in x : y' = i /\ x' = {1}
Next == x = {} /\ y = 0 /\ (A \cdot B)
I == y # 2",
            cfg: "INVARIANT I",
            exit: 12,
            counts: Some((4, 3)),
            depth: 0,
            trace: &["{} 0", "{1} 2"],
        },
        Case {
            name: "FEnumE",
            state: r"VARIABLES x, y
vars == <<x, y>>
Init == x = {} /\ y = 0",
            defs: r"A == x' = {3, 1, 2} /\ y' = y
B == \E i \in x : y' = i /\ x' = {1}
Next == UNCHANGED vars
I == ENABLED (A \cdot (B /\ y' = 2))",
            cfg: "INVARIANT I",
            exit: 0,
            counts: Some((2, 1)),
            depth: 1,
            trace: &[],
        },
        Case {
            name: "FEnumP",
            state: r"VARIABLES x, y
vars == <<x, y>>
Init == x = {} /\ y = 0",
            defs: r"A == x' = {3, 1, 2} /\ y' = y
B == \E i \in x : y' = i /\ x' = {1}
Next == x = {} /\ y = 0 /\ x' = {1} /\ y' \in 1..3
P == [][A \cdot B]_vars",
            cfg: "PROPERTY P",
            exit: 0,
            counts: Some((4, 4)),
            depth: 2,
            trace: &[],
        },
        Case {
            name: "FCupN",
            state: r"VARIABLES x, y
vars == <<x, y>>
Init == x = {} /\ y = 0",
            defs: r"A == x' = {3, 2} \cup {1} /\ y' = y
B == \E i \in x : y' = i /\ x' = {1}
Next == x = {} /\ y = 0 /\ (A \cdot B)
I == y # 2",
            cfg: "INVARIANT I",
            exit: 12,
            counts: Some((4, 3)),
            depth: 0,
            trace: &["{} 0", "{1} 2"],
        },
        Case {
            name: "FCupE",
            state: r"VARIABLES x, y
vars == <<x, y>>
Init == x = {} /\ y = 0",
            defs: r"A == x' = {3, 2} \cup {1} /\ y' = y
B == \E i \in x : y' = i /\ x' = {1}
Next == UNCHANGED vars
I == ENABLED (A \cdot (B /\ y' = 2))",
            cfg: "INVARIANT I",
            exit: 0,
            counts: Some((2, 1)),
            depth: 1,
            trace: &[],
        },
        Case {
            name: "FCupP",
            state: r"VARIABLES x, y
vars == <<x, y>>
Init == x = {} /\ y = 0",
            defs: r"A == x' = {3, 2} \cup {1} /\ y' = y
B == \E i \in x : y' = i /\ x' = {1}
Next == x = {} /\ y = 0 /\ x' = {1} /\ y' \in 1..3
P == [][A \cdot B]_vars",
            cfg: "PROPERTY P",
            exit: 0,
            counts: Some((4, 4)),
            depth: 2,
            trace: &[],
        },
        Case {
            name: "FCupStateN",
            state: r"VARIABLES x, y
vars == <<x, y>>
Init == x = {} /\ y = 0",
            defs: r"A == x' = x \cup {3, 1, 2} /\ y' = y
B == \E i \in x : y' = i /\ x' = {1}
Next == x = {} /\ y = 0 /\ (A \cdot B)
I == y # 2",
            cfg: "INVARIANT I",
            exit: 12,
            counts: Some((4, 3)),
            depth: 0,
            trace: &["{} 0", "{1} 2"],
        },
        Case {
            name: "FCupStateE",
            state: r"VARIABLES x, y
vars == <<x, y>>
Init == x = {} /\ y = 0",
            defs: r"A == x' = x \cup {3, 1, 2} /\ y' = y
B == \E i \in x : y' = i /\ x' = {1}
Next == UNCHANGED vars
I == ENABLED (A \cdot (B /\ y' = 2))",
            cfg: "INVARIANT I",
            exit: 0,
            counts: Some((2, 1)),
            depth: 1,
            trace: &[],
        },
        Case {
            name: "FCupStateP",
            state: r"VARIABLES x, y
vars == <<x, y>>
Init == x = {} /\ y = 0",
            defs: r"A == x' = x \cup {3, 1, 2} /\ y' = y
B == \E i \in x : y' = i /\ x' = {1}
Next == x = {} /\ y = 0 /\ x' = {1} /\ y' \in 1..3
P == [][A \cdot B]_vars",
            cfg: "PROPERTY P",
            exit: 0,
            counts: Some((4, 4)),
            depth: 2,
            trace: &[],
        },
        Case {
            name: "FIvalN",
            state: r"VARIABLES x, y
vars == <<x, y>>
Init == x = {} /\ y = 0",
            defs: r"A == x' = 1..3 /\ y' = y
B == \E i \in x : y' = i /\ x' = {1}
Next == x = {} /\ y = 0 /\ (A \cdot B)
I == y # 2",
            cfg: "INVARIANT I",
            exit: 12,
            counts: Some((4, 3)),
            depth: 0,
            trace: &["{} 0", "{1} 2"],
        },
        Case {
            name: "FIvalE",
            state: r"VARIABLES x, y
vars == <<x, y>>
Init == x = {} /\ y = 0",
            defs: r"A == x' = 1..3 /\ y' = y
B == \E i \in x : y' = i /\ x' = {1}
Next == UNCHANGED vars
I == ENABLED (A \cdot (B /\ y' = 2))",
            cfg: "INVARIANT I",
            exit: 0,
            counts: Some((2, 1)),
            depth: 1,
            trace: &[],
        },
        Case {
            name: "FIvalP",
            state: r"VARIABLES x, y
vars == <<x, y>>
Init == x = {} /\ y = 0",
            defs: r"A == x' = 1..3 /\ y' = y
B == \E i \in x : y' = i /\ x' = {1}
Next == x = {} /\ y = 0 /\ x' = {1} /\ y' \in 1..3
P == [][A \cdot B]_vars",
            cfg: "PROPERTY P",
            exit: 0,
            counts: Some((4, 4)),
            depth: 2,
            trace: &[],
        },
        Case {
            name: "FFilterN",
            state: r"VARIABLES x, y
vars == <<x, y>>
Init == x = {} /\ y = 0",
            defs: r"A == x' = {i \in {3, 2, 1, 0} : i > 0} /\ y' = y
B == \E i \in x : y' = i /\ x' = {1}
Next == x = {} /\ y = 0 /\ (A \cdot B)
I == y # 2",
            cfg: "INVARIANT I",
            exit: 12,
            counts: Some((4, 3)),
            depth: 0,
            trace: &["{} 0", "{1} 2"],
        },
        Case {
            name: "FFilterE",
            state: r"VARIABLES x, y
vars == <<x, y>>
Init == x = {} /\ y = 0",
            defs: r"A == x' = {i \in {3, 2, 1, 0} : i > 0} /\ y' = y
B == \E i \in x : y' = i /\ x' = {1}
Next == UNCHANGED vars
I == ENABLED (A \cdot (B /\ y' = 2))",
            cfg: "INVARIANT I",
            exit: 0,
            counts: Some((2, 1)),
            depth: 1,
            trace: &[],
        },
        Case {
            name: "FFilterP",
            state: r"VARIABLES x, y
vars == <<x, y>>
Init == x = {} /\ y = 0",
            defs: r"A == x' = {i \in {3, 2, 1, 0} : i > 0} /\ y' = y
B == \E i \in x : y' = i /\ x' = {1}
Next == x = {} /\ y = 0 /\ x' = {1} /\ y' \in 1..3
P == [][A \cdot B]_vars",
            cfg: "PROPERTY P",
            exit: 0,
            counts: Some((4, 4)),
            depth: 2,
            trace: &[],
        },
        Case {
            name: "FMapN",
            state: r"VARIABLES x, y
vars == <<x, y>>
Init == x = {} /\ y = 0",
            defs: r"A == x' = {4 - i : i \in 1..3} /\ y' = y
B == \E i \in x : y' = i /\ x' = {1}
Next == x = {} /\ y = 0 /\ (A \cdot B)
I == y # 2",
            cfg: "INVARIANT I",
            exit: 12,
            counts: Some((4, 3)),
            depth: 0,
            trace: &["{} 0", "{1} 2"],
        },
        Case {
            name: "FMapE",
            state: r"VARIABLES x, y
vars == <<x, y>>
Init == x = {} /\ y = 0",
            defs: r"A == x' = {4 - i : i \in 1..3} /\ y' = y
B == \E i \in x : y' = i /\ x' = {1}
Next == UNCHANGED vars
I == ENABLED (A \cdot (B /\ y' = 2))",
            cfg: "INVARIANT I",
            exit: 0,
            counts: Some((2, 1)),
            depth: 1,
            trace: &[],
        },
        Case {
            name: "FMapP",
            state: r"VARIABLES x, y
vars == <<x, y>>
Init == x = {} /\ y = 0",
            defs: r"A == x' = {4 - i : i \in 1..3} /\ y' = y
B == \E i \in x : y' = i /\ x' = {1}
Next == x = {} /\ y = 0 /\ x' = {1} /\ y' \in 1..3
P == [][A \cdot B]_vars",
            cfg: "PROPERTY P",
            exit: 0,
            counts: Some((4, 4)),
            depth: 2,
            trace: &[],
        },
        Case {
            name: "FSubN",
            state: r"VARIABLES x, y
vars == <<x, y>>
Init == x = {} /\ y = 0",
            defs: r"A == x' = {{2, 1}, {1}} /\ y' = y
B == \E i \in x : y' = Cardinality(i) /\ x' = {1}
Next == x = {} /\ y = 0 /\ (A \cdot B)
I == y # 2",
            cfg: "INVARIANT I",
            exit: 12,
            counts: Some((4, 3)),
            depth: 0,
            trace: &["{} 0", "{1} 2"],
        },
        Case {
            name: "FSubE",
            state: r"VARIABLES x, y
vars == <<x, y>>
Init == x = {} /\ y = 0",
            defs: r"A == x' = {{2, 1}, {1}} /\ y' = y
B == \E i \in x : y' = Cardinality(i) /\ x' = {1}
Next == UNCHANGED vars
I == ENABLED (A \cdot (B /\ y' = 2))",
            cfg: "INVARIANT I",
            exit: 0,
            counts: Some((2, 1)),
            depth: 1,
            trace: &[],
        },
        Case {
            name: "FSubP",
            state: r"VARIABLES x, y
vars == <<x, y>>
Init == x = {} /\ y = 0",
            defs: r"A == x' = {{2, 1}, {1}} /\ y' = y
B == \E i \in x : y' = Cardinality(i) /\ x' = {1}
Next == x = {} /\ y = 0 /\ x' = {1} /\ y' \in 1..3
P == [][A \cdot B]_vars",
            cfg: "PROPERTY P",
            exit: 13,
            counts: Some((4, 4)),
            depth: 0,
            trace: &["{} 0", "{1} 3"],
        },
        Case {
            name: "FChooseN",
            state: r"VARIABLES x, y
vars == <<x, y>>
Init == x = {} /\ y = 0",
            defs: r"A == x' = {3, 1, 2} /\ y' = y
B == y' = (CHOOSE i \in x : i > 1) /\ x' = {1}
Next == x = {} /\ y = 0 /\ (A \cdot B)
I == y # 2",
            cfg: "INVARIANT I",
            exit: 12,
            counts: Some((3, 2)),
            depth: 0,
            trace: &["{} 0", "{1} 2"],
        },
        Case {
            name: "FChooseE",
            state: r"VARIABLES x, y
vars == <<x, y>>
Init == x = {} /\ y = 0",
            defs: r"A == x' = {3, 1, 2} /\ y' = y
B == y' = (CHOOSE i \in x : i > 1) /\ x' = {1}
Next == UNCHANGED vars
I == ENABLED (A \cdot (B /\ y' = 2))",
            cfg: "INVARIANT I",
            exit: 0,
            counts: Some((2, 1)),
            depth: 1,
            trace: &[],
        },
        Case {
            name: "FChooseP",
            state: r"VARIABLES x, y
vars == <<x, y>>
Init == x = {} /\ y = 0",
            defs: r"A == x' = {3, 1, 2} /\ y' = y
B == y' = (CHOOSE i \in x : i > 1) /\ x' = {1}
Next == x = {} /\ y = 0 /\ x' = {1} /\ y' \in 1..3
P == [][A \cdot B]_vars",
            cfg: "PROPERTY P",
            exit: 13,
            counts: Some((2, 2)),
            depth: 0,
            trace: &["{} 0", "{1} 1"],
        },
        Case {
            name: "FFunN",
            state: r"VARIABLES x, y
vars == <<x, y>>
Init == x = {} /\ y = 0",
            defs: r"A == x' = [i \in 1..3 |-> 4 - i] /\ y' = y
B == \E i \in DOMAIN x : y' = x[i] /\ x' = {1}
Next == x = {} /\ y = 0 /\ (A \cdot B)
I == y # 2",
            cfg: "INVARIANT I",
            exit: 12,
            counts: Some((4, 3)),
            depth: 0,
            trace: &["{} 0", "{1} 2"],
        },
        Case {
            name: "FFunE",
            state: r"VARIABLES x, y
vars == <<x, y>>
Init == x = {} /\ y = 0",
            defs: r"A == x' = [i \in 1..3 |-> 4 - i] /\ y' = y
B == \E i \in DOMAIN x : y' = x[i] /\ x' = {1}
Next == UNCHANGED vars
I == ENABLED (A \cdot (B /\ y' = 2))",
            cfg: "INVARIANT I",
            exit: 0,
            counts: Some((2, 1)),
            depth: 1,
            trace: &[],
        },
        Case {
            name: "FFunP",
            state: r"VARIABLES x, y
vars == <<x, y>>
Init == x = {} /\ y = 0",
            defs: r"A == x' = [i \in 1..3 |-> 4 - i] /\ y' = y
B == \E i \in DOMAIN x : y' = x[i] /\ x' = {1}
Next == x = {} /\ y = 0 /\ x' = {1} /\ y' \in 1..3
P == [][A \cdot B]_vars",
            cfg: "PROPERTY P",
            exit: 0,
            counts: Some((4, 4)),
            depth: 2,
            trace: &[],
        },
        Case {
            name: "FFunSeqN",
            state: r"VARIABLES x, y
vars == <<x, y>>
Init == x = {} /\ y = 0",
            defs: r"A == x' = [i \in 1..3 |-> 4 - i] /\ y' = y
B == y' = Len(Tail(x)) /\ x' = {1}
Next == x = {} /\ y = 0 /\ (A \cdot B)
I == y # 2",
            cfg: "INVARIANT I",
            exit: 12,
            counts: Some((3, 2)),
            depth: 0,
            trace: &["{} 0", "{1} 2"],
        },
        Case {
            name: "FFunSeqE",
            state: r"VARIABLES x, y
vars == <<x, y>>
Init == x = {} /\ y = 0",
            defs: r"A == x' = [i \in 1..3 |-> 4 - i] /\ y' = y
B == y' = Len(Tail(x)) /\ x' = {1}
Next == UNCHANGED vars
I == ENABLED (A \cdot (B /\ y' = 2))",
            cfg: "INVARIANT I",
            exit: 0,
            counts: Some((2, 1)),
            depth: 1,
            trace: &[],
        },
        Case {
            name: "FFunSeqP",
            state: r"VARIABLES x, y
vars == <<x, y>>
Init == x = {} /\ y = 0",
            defs: r"A == x' = [i \in 1..3 |-> 4 - i] /\ y' = y
B == y' = Len(Tail(x)) /\ x' = {1}
Next == x = {} /\ y = 0 /\ x' = {1} /\ y' \in 1..3
P == [][A \cdot B]_vars",
            cfg: "PROPERTY P",
            exit: 13,
            counts: Some((2, 2)),
            depth: 0,
            trace: &["{} 0", "{1} 1"],
        },
        Case {
            name: "FTupN",
            state: r"VARIABLES x, y
vars == <<x, y>>
Init == x = {} /\ y = 0",
            defs: r"A == x' = <<3, 2, 1>> /\ y' = y
B == y' = x[Len(x)] + 1 /\ x' = {1}
Next == x = {} /\ y = 0 /\ (A \cdot B)
I == y # 2",
            cfg: "INVARIANT I",
            exit: 12,
            counts: Some((3, 2)),
            depth: 0,
            trace: &["{} 0", "{1} 2"],
        },
        Case {
            name: "FTupE",
            state: r"VARIABLES x, y
vars == <<x, y>>
Init == x = {} /\ y = 0",
            defs: r"A == x' = <<3, 2, 1>> /\ y' = y
B == y' = x[Len(x)] + 1 /\ x' = {1}
Next == UNCHANGED vars
I == ENABLED (A \cdot (B /\ y' = 2))",
            cfg: "INVARIANT I",
            exit: 0,
            counts: Some((2, 1)),
            depth: 1,
            trace: &[],
        },
        Case {
            name: "FTupP",
            state: r"VARIABLES x, y
vars == <<x, y>>
Init == x = {} /\ y = 0",
            defs: r"A == x' = <<3, 2, 1>> /\ y' = y
B == y' = x[Len(x)] + 1 /\ x' = {1}
Next == x = {} /\ y = 0 /\ x' = {1} /\ y' \in 1..3
P == [][A \cdot B]_vars",
            cfg: "PROPERTY P",
            exit: 13,
            counts: Some((2, 2)),
            depth: 0,
            trace: &["{} 0", "{1} 1"],
        },
        Case {
            name: "FPowN",
            state: r"VARIABLES x, y
vars == <<x, y>>
Init == x = {} /\ y = 0",
            defs: r"A == x' = SUBSET {1, 2} /\ y' = y
B == \E i \in x : i # {} /\ y' = Cardinality(i) /\ x' = {1}
Next == x = {} /\ y = 0 /\ (A \cdot B)
I == y # 2",
            cfg: "INVARIANT I",
            exit: 12,
            counts: Some((5, 3)),
            depth: 0,
            trace: &["{} 0", "{1} 2"],
        },
        Case {
            name: "FPowE",
            state: r"VARIABLES x, y
vars == <<x, y>>
Init == x = {} /\ y = 0",
            defs: r"A == x' = SUBSET {1, 2} /\ y' = y
B == \E i \in x : i # {} /\ y' = Cardinality(i) /\ x' = {1}
Next == UNCHANGED vars
I == ENABLED (A \cdot (B /\ y' = 2))",
            cfg: "INVARIANT I",
            exit: 0,
            counts: Some((2, 1)),
            depth: 1,
            trace: &[],
        },
        Case {
            name: "FPowP",
            state: r"VARIABLES x, y
vars == <<x, y>>
Init == x = {} /\ y = 0",
            defs: r"A == x' = SUBSET {1, 2} /\ y' = y
B == \E i \in x : i # {} /\ y' = Cardinality(i) /\ x' = {1}
Next == x = {} /\ y = 0 /\ x' = {1} /\ y' \in 1..3
P == [][A \cdot B]_vars",
            cfg: "PROPERTY P",
            exit: 13,
            counts: Some((4, 4)),
            depth: 0,
            trace: &["{} 0", "{1} 3"],
        },
    ]);
}

/// TLC evaluates an argument and a LET definition again in the state the second operand reads
#[test]
fn a_name_is_read_in_the_state_that_uses_it() {
    answers(&[
        Case {
            name: "LetOuter",
            state: XY,
            defs: r"Next == x < 3 /\ LET v == x + 1 IN (x' = v /\ y' = y) \cdot (x' = v /\ y' = v)",
            cfg: "",
            exit: 0,
            counts: Some((5, 3)),
            depth: 3,
            trace: &[],
        },
        Case {
            name: "LetOuterUsed",
            state: XY,
            defs: r"Next == x < 3 /\ LET v == x + 1 IN v > 0 /\ ((x' = v /\ y' = y) \cdot (x' = v /\ y' = v))",
            cfg: "",
            exit: 0,
            counts: Some((5, 3)),
            depth: 3,
            trace: &[],
        },
        Case {
            name: "LetOuterEn",
            state: XY,
            defs: r"Next == x < 3 /\ x' = x + 1 /\ y' = x
E == LET v == x + 1 IN ENABLED ((x' = v /\ y' = y) \cdot (x' = v /\ y' = v /\ v < 4))",
            cfg: "INVARIANT E",
            exit: 12,
            counts: Some((3, 3)),
            depth: 0,
            trace: &["0 0", "1 0", "2 1"],
        },
        Case {
            name: "LetOuterProp",
            state: XY,
            defs: r"Next == x < 3 /\ x' = x + 1 /\ y' = x
P == [][LET v == x + 1 IN (x' = v /\ y' = y) \cdot (x' = v)]_vars",
            cfg: "PROPERTY P",
            exit: 13,
            counts: Some((2, 2)),
            depth: 0,
            trace: &["0 0", "1 0"],
        },
        Case {
            name: "LetOuterProp2",
            state: XY,
            defs: r"Next == x < 3 /\ x' = x + 1 /\ y' = x
P == [][LET v == x + 1 IN v > 0 /\ ((x' = x /\ y' = y) \cdot (x' = v))]_vars",
            cfg: "PROPERTY P",
            exit: 0,
            counts: Some((4, 4)),
            depth: 4,
            trace: &[],
        },
        Case {
            name: "ArgOuter",
            state: XY,
            defs: r"Op(v) == (x' = v /\ y' = y) \cdot (x' = v /\ y' = v)
Next == x < 3 /\ Op(x + 1)",
            cfg: "",
            exit: 0,
            counts: Some((5, 3)),
            depth: 3,
            trace: &[],
        },
        Case {
            name: "ArgOuterEn",
            state: XY,
            defs: r"Op(v) == (x' = v /\ y' = y) \cdot (x' = v /\ y' = v /\ v < 4)
Next == x < 3 /\ x' = x + 1 /\ y' = x
E == ENABLED Op(x + 1)",
            cfg: "INVARIANT E",
            exit: 12,
            counts: Some((3, 3)),
            depth: 0,
            trace: &["0 0", "1 0", "2 1"],
        },
        Case {
            name: "ArgUsed",
            state: XY,
            defs: r"Op(v) == v > 0 /\ ((x' = v /\ y' = y) \cdot (x' = v /\ y' = v))
Next == x < 3 /\ Op(x + 1)",
            cfg: "",
            exit: 0,
            counts: Some((5, 3)),
            depth: 3,
            trace: &[],
        },
        Case {
            name: "ArgPrime",
            state: XY,
            defs: r"Op(v) == x' = x + 1 /\ ((y' = v /\ x' = x + 1) \cdot (y' = v + y))
Next == x < 3 /\ Op(x)",
            cfg: "",
            exit: 0,
            counts: Some((1, 1)),
            depth: 1,
            trace: &[],
        },
        Case {
            name: "ExOuter",
            state: XY,
            defs: r"Next == x < 3 /\ \E i \in 1..2 : (x' = x + i /\ y' = i) \cdot (x' = x /\ y' = y + i)",
            cfg: "",
            exit: 0,
            counts: Some((17, 7)),
            depth: 3,
            trace: &[],
        },
        Case {
            name: "ExOuterEn",
            state: XY,
            defs: r"Next == x < 3 /\ x' = x + 1 /\ y' = x
E == \E i \in 1..2 : ENABLED ((x' = x + i /\ y' = i) \cdot (x = 4 /\ x' = x /\ y' = y + i))",
            cfg: "INVARIANT E",
            exit: 12,
            counts: None,
            depth: 0,
            trace: &["0 0"],
        },
        Case {
            name: "DefState",
            state: XY,
            defs: r"D == x + 1
Next == x < 3 /\ ((x' = D /\ y' = y) \cdot (x' = D /\ y' = D))",
            cfg: "",
            exit: 0,
            counts: Some((5, 3)),
            depth: 3,
            trace: &[],
        },
        Case {
            name: "CapAct",
            state: XY,
            defs: r"Init2 == TRUE
Next == x < 3 /\ ((x' = x + 1 /\ y' = {x}) \cdot (x' = Cardinality(y) + x /\ y' = 0))",
            cfg: "",
            exit: 0,
            counts: Some((5, 3)),
            depth: 3,
            trace: &[],
        },
        Case {
            name: "ArgNest",
            state: XY,
            defs: r"Op(v) == (x' = v /\ y' = y) \cdot (x' = v /\ y' = v)
Oq(v) == Op(v + 1)
Next == x < 3 /\ Oq(x)",
            cfg: "",
            exit: 0,
            counts: Some((5, 3)),
            depth: 3,
            trace: &[],
        },
        Case {
            name: "ArgLet",
            state: XY,
            defs: r"Next == x < 3 /\ LET Op(v) == (x' = v /\ y' = y) \cdot (x' = v /\ y' = v) IN Op(x + 1)",
            cfg: "",
            exit: 0,
            counts: Some((5, 3)),
            depth: 3,
            trace: &[],
        },
        Case {
            name: "ArgFnl",
            state: XY,
            defs: r"D == x + 1
Op(v) == (x' = v /\ y' = y) \cdot (x' = v /\ y' = v)
Next == x < 3 /\ Op(D)",
            cfg: "",
            exit: 0,
            counts: Some((5, 3)),
            depth: 3,
            trace: &[],
        },
        Case {
            name: "ArgConst",
            state: XY,
            defs: r"Op(v) == (x' = v /\ y' = y) \cdot (x' = x + v /\ y' = v)
Next == x < 3 /\ Op(2)",
            cfg: "",
            exit: 0,
            counts: Some((3, 2)),
            depth: 2,
            trace: &[],
        },
        Case {
            name: "ArgSet",
            state: XY,
            defs: r"Op(S) == (\E i \in S : x' = i /\ y' = y) \cdot (\E i \in S : x' = i /\ y' = i)
Next == x < 3 /\ Op({x, x + 1})",
            cfg: "",
            exit: 0,
            counts: Some((19, 5)),
            depth: 3,
            trace: &[],
        },
        Case {
            name: "ArgRec",
            state: XY,
            defs: r"RECURSIVE R(_, _)
R(i, v) == IF i = 0 THEN x' = v /\ y' = y ELSE (x' = v /\ y' = y) \cdot R(i - 1, v + 1)
Next == x < 3 /\ R(2, x + 1)",
            cfg: "",
            exit: 0,
            counts: Some((3, 2)),
            depth: 2,
            trace: &[],
        },
        Case {
            name: "ArgAct",
            state: XY,
            defs: r"Op(C) == (x' = x + 1 /\ y' = y) \cdot C
Next == x < 3 /\ Op(x' = x + 1 /\ y' = x)",
            cfg: "",
            exit: 0,
            counts: Some((5, 3)),
            depth: 3,
            trace: &[],
        },
        Case {
            name: "ArgProp",
            state: XY,
            defs: r"Op(v) == (x' = v /\ y' = y) \cdot (x' = v)
Next == x < 3 /\ x' = x + 2 /\ y' = y
P == [][Op(x + 1)]_vars",
            cfg: "PROPERTY P",
            exit: 0,
            counts: Some((3, 3)),
            depth: 3,
            trace: &[],
        },
    ]);
}

/// Functions, recursive definitions, CASE and Assert as operands
#[test]
fn an_operand_may_be_any_action() {
    answers(&[
        Case {
            name: "FormEnumChoice",
            state: XY,
            defs: r"Next == x = 0 /\ ((x' = 1 /\ y' = 0) \cdot (\E i \in {3, 1, 2} : x' = i /\ y' = i))
I == x # 2",
            cfg: "INVARIANT I",
            exit: 12,
            counts: Some((4, 3)),
            depth: 0,
            trace: &["0 0", "2 2"],
        },
        Case {
            name: "FnAct",
            state: XY,
            defs: r"F[i \in 1..2] == x' = x + i /\ y' = y
Next == x < 3 /\ (F[1] \cdot F[2])",
            cfg: "",
            exit: 0,
            counts: Some((3, 2)),
            depth: 2,
            trace: &[],
        },
        Case {
            name: "FnActEn",
            state: XY,
            defs: r"F[i \in 1..2] == x' = x + i /\ y' = y
Next == x < 3 /\ x' = x + 1 /\ y' = x
E == ENABLED (F[1] \cdot (F[2] /\ x' < 6))",
            cfg: "INVARIANT E",
            exit: 12,
            counts: Some((4, 4)),
            depth: 0,
            trace: &["0 0", "1 0", "2 1", "3 2"],
        },
        Case {
            name: "RecAct",
            state: XY,
            defs: r"RECURSIVE R(_)
R(i) == IF i = 0 THEN x' = x /\ y' = y ELSE (x' = x + 1 /\ y' = y) \cdot R(i - 1)
Next == x < 3 /\ R(2)",
            cfg: "",
            exit: 0,
            counts: Some((5, 3)),
            depth: 3,
            trace: &[],
        },
        Case {
            name: "RecActEn",
            state: XY,
            defs: r"RECURSIVE R(_)
R(i) == IF i = 0 THEN x' = x /\ y' = y ELSE (x' = x + 1 /\ y' = y) \cdot R(i - 1)
Next == x < 3 /\ x' = x + 1 /\ y' = x
E == ENABLED (R(2) /\ x' < 5)",
            cfg: "INVARIANT E",
            exit: 12,
            counts: Some((4, 4)),
            depth: 0,
            trace: &["0 0", "1 0", "2 1", "3 2"],
        },
        Case {
            name: "CaseAct",
            state: XY,
            defs: r"Next == x < 3 /\ ((CASE x = 0 -> x' = 1 [] x > 0 -> x' \in {x, x + 1}) \cdot (IF x = 1 THEN x' = 2 ELSE x' = x + 1)) /\ y' = x",
            cfg: "",
            exit: 0,
            counts: Some((7, 4)),
            depth: 3,
            trace: &[],
        },
        Case {
            name: "ImplAct",
            state: XY,
            defs: r"Next == x < 3 /\ ((x' = x + 1 /\ y' = y) \cdot ((x = 1) => x' = 3)) /\ y' = 0 /\ x' = x + 2",
            cfg: "",
            exit: 0,
            counts: Some((1, 1)),
            depth: 1,
            trace: &[],
        },
        Case {
            name: "Assert1",
            state: XY,
            defs: r#"Next == x < 3 /\ ((x' = x + 1 /\ y' = y) \cdot (Assert(x < 3, "no") /\ x' = x /\ y' = y))"#,
            cfg: "",
            exit: 14,
            counts: Some((6, 3)),
            depth: 0,
            trace: &["0 0", "1 0", "2 0"],
        },
        Case {
            name: "AssertEn",
            state: XY,
            defs: r#"Next == x < 3 /\ x' = x + 1 /\ y' = x
E == ENABLED ((x' = x + 1 /\ y' = y) \cdot (Assert(x < 3, "no") /\ x' = x /\ y' = y))"#,
            cfg: "INVARIANT E",
            exit: 76,
            counts: Some((3, 3)),
            depth: 0,
            trace: &["0 0", "1 0", "2 1"],
        },
    ]);
}

/// A composition inside an INSTANCE
#[test]
fn an_instance_composes_the_variables_it_is_given() {
    answers(&[
        Case {
            name: "InstNext",
            state: r"---- MODULE CdotInner ----
EXTENDS Integers
VARIABLE v, w
IA == v' = v + 1 /\ w' = w
IB == v' = v + 1 /\ w' = v
IC == IA \cdot IB
IE == ENABLED (IA \cdot (IB /\ v' < 5))
IG == ENABLED IC
====
VARIABLES x, y
vars == <<x, y>>
Init == x = 0 /\ y = 0",
            defs: r"In == INSTANCE CdotInner WITH v <- x, w <- y
Next == x < 3 /\ In!IC",
            cfg: "",
            exit: 0,
            counts: Some((5, 3)),
            depth: 3,
            trace: &[],
        },
        Case {
            name: "InstEn",
            state: r"---- MODULE CdotInner ----
EXTENDS Integers
VARIABLE v, w
IA == v' = v + 1 /\ w' = w
IB == v' = v + 1 /\ w' = v
IC == IA \cdot IB
IE == ENABLED (IA \cdot (IB /\ v' < 5))
IG == ENABLED IC
====
VARIABLES x, y
vars == <<x, y>>
Init == x = 0 /\ y = 0",
            defs: r"In == INSTANCE CdotInner WITH v <- x, w <- y
Next == x < 3 /\ x' = x + 1 /\ y' = x
E == In!IE",
            cfg: "INVARIANT E",
            exit: 12,
            counts: Some((4, 4)),
            depth: 0,
            trace: &["0 0", "1 0", "2 1", "3 2"],
        },
        Case {
            name: "InstProp",
            state: r"---- MODULE CdotInner ----
EXTENDS Integers
VARIABLE v, w
IA == v' = v + 1 /\ w' = w
IB == v' = v + 1 /\ w' = v
IC == IA \cdot IB
IE == ENABLED (IA \cdot (IB /\ v' < 5))
IG == ENABLED IC
====
VARIABLES x, y
vars == <<x, y>>
Init == x = 0 /\ y = 0",
            defs: r"In == INSTANCE CdotInner WITH v <- x, w <- y
Next == x < 3 /\ In!IC
P == [][In!IC]_vars",
            cfg: "PROPERTY P",
            exit: 0,
            counts: Some((5, 3)),
            depth: 3,
            trace: &[],
        },
        Case {
            name: "InstPropExpr",
            state: r"---- MODULE CdotInner ----
EXTENDS Integers
VARIABLE v, w
IA == v' = v + 1 /\ w' = w
IB == v' = v + 1 /\ w' = v
IC == IA \cdot IB
IE == ENABLED (IA \cdot (IB /\ v' < 5))
IG == ENABLED IC
====
VARIABLES x, y
vars == <<x, y>>
Init == x = 0 /\ y = 0",
            defs: r"In == INSTANCE CdotInner WITH v <- x + 1, w <- y
Next == x < 3 /\ x' = x + 1 /\ y' = x
P == [][In!IC]_vars",
            cfg: "PROPERTY P",
            exit: 75,
            counts: Some((2, 2)),
            depth: 0,
            trace: &["0 0", "1 0"],
        },
        Case {
            name: "InstSwap",
            state: r"---- MODULE CdotInner ----
EXTENDS Integers
VARIABLE v, w
IA == v' = v + 1 /\ w' = w
IB == v' = v + 1 /\ w' = v
IC == IA \cdot IB
IE == ENABLED (IA \cdot (IB /\ v' < 5))
IG == ENABLED IC
====
VARIABLES x, y
vars == <<x, y>>
Init == x = 0 /\ y = 0",
            defs: r"In == INSTANCE CdotInner WITH v <- y, w <- x
Next == x < 3 /\ x' = x + 1 /\ y' = x
E == In!IE",
            cfg: "INVARIANT E",
            exit: 0,
            counts: Some((4, 4)),
            depth: 4,
            trace: &[],
        },
    ]);
}

/// TLC's ENABLED loses the variables of an instance, so it stops on these or calls the first state
/// wrong. These are the sound answers, which its answer must not replace
#[test]
fn enabled_in_an_instance_reads_the_state_between() {
    answers(&[
        Case {
            name: "InstEnExpr",
            state: r"---- MODULE CdotInner ----
EXTENDS Integers
VARIABLE v, w
IA == v' = v + 1 /\ w' = w
IB == v' = v + 1 /\ w' = v
IC == IA \cdot IB
IE == ENABLED (IA \cdot (IB /\ v' < 5))
IG == ENABLED IC
====
VARIABLES x, y
vars == <<x, y>>
Init == x = 0 /\ y = 0",
            defs: r"In == INSTANCE CdotInner WITH v <- x + 1, w <- y
Next == x < 3 /\ x' = x + 1 /\ y' = x
E == In!IE",
            cfg: "INVARIANT E",
            exit: 12,
            counts: Some((3, 3)),
            depth: 0,
            trace: &["0 0", "1 0", "2 1"],
        },
        Case {
            name: "InstEnFresh",
            state: r"---- MODULE CdotInner ----
EXTENDS Integers
VARIABLE v, w
IA == v' = v + 1 /\ w' = w
IB == v' = v + 1 /\ w' = v
IC == IA \cdot IB
IE == ENABLED (IA \cdot (IB /\ v' < 5))
IG == ENABLED IC
====
VARIABLES x, y
vars == <<x, y>>
Init == x = 0 /\ y = 0",
            defs: r"In == INSTANCE CdotInner WITH v <- x + 1, w <- y
Next == x < 3 /\ x' = x + 1 /\ y' = x
E == In!IG",
            cfg: "INVARIANT E",
            exit: 0,
            counts: Some((4, 4)),
            depth: 4,
            trace: &[],
        },
        Case {
            name: "InstSame",
            state: r"---- MODULE CdotInner ----
EXTENDS Integers
VARIABLE v, w
IA == v' = v + 1 /\ w' = w
IB == v' = v + 1 /\ w' = v
IC == IA \cdot IB
IE == ENABLED (IA \cdot (IB /\ v' < 5))
IG == ENABLED IC
====
VARIABLES x, y
vars == <<x, y>>
Init == x = 0 /\ y = 0",
            defs: r"In == INSTANCE CdotInner WITH v <- x, w <- x
Next == x < 3 /\ x' = x + 1 /\ y' = x
E == In!IE",
            cfg: "INVARIANT E",
            exit: 12,
            counts: Some((4, 4)),
            depth: 0,
            trace: &["0 0", "1 0", "2 1", "3 2"],
        },
        Case {
            name: "InstTwoExpr",
            state: r"---- MODULE CdotInner ----
EXTENDS Integers
VARIABLE v, w
IA == v' = v + 1 /\ w' = w
IB == v' = v + 1 /\ w' = v
IC == IA \cdot IB
IE == ENABLED (IA \cdot (IB /\ v' < 5))
IG == ENABLED IC
====
VARIABLES x, y
vars == <<x, y>>
Init == x = 0 /\ y = 0",
            defs: r"In == INSTANCE CdotInner WITH v <- x + y, w <- y + 1
Next == x < 3 /\ x' = x + 1 /\ y' = x
E == In!IE",
            cfg: "INVARIANT E",
            exit: 12,
            counts: Some((3, 3)),
            depth: 0,
            trace: &["0 0", "1 0", "2 1"],
        },
        Case {
            name: "InstNextEn",
            state: r"---- MODULE CdotInner ----
EXTENDS Integers
VARIABLE v, w
IA == v' = v + 1 /\ w' = w
IB == v' = v + 1 /\ w' = v
IC == IA \cdot IB
IE == ENABLED (IA \cdot (IB /\ v' < 5))
IG == ENABLED IC
====
VARIABLES x, y
vars == <<x, y>>
Init == x = 0 /\ y = 0",
            defs: r"In == INSTANCE CdotInner WITH v <- x + 1, w <- y
Next == x < 3 /\ In!IE /\ x' = x + 1 /\ y' = y",
            cfg: "",
            exit: 0,
            counts: Some((3, 3)),
            depth: 3,
            trace: &[],
        },
    ]);
}
