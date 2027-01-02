//! TLC checks each state in an order fixed per mode (`warpspec_abi::check_order`): its search
//! runs a successor's CONSTRAINT, ACTION_CONSTRAINT and seen test before its invariants and
//! action properties, and checks the action properties of a seen successor too, while its
//! simulator checks the invariants and action properties first. Each case makes two
//! adjacent checks fail distinguishably on one state, so a run that takes them in another
//! order answers otherwise. Every engine gives TLC's answer for each mode or refuses the run

use std::path::Path;

use serde_json::Value;

use crate::evaluation_order::{
    Decline, assert_decline_noted, assert_declined, forces_compiled, leaves_initial_open,
};
use crate::harness::AUTO_COLD;
use crate::support::{check, check_all_modes, stopped_counts, tlc, write_spec};

/// Every mode runs on both forced compilers, the interpreter and a cold automatic check
const BACKENDS: crate::harness::BackendList = crate::harness::BackendList {
    all: &["interp", AUTO_COLD, "jit", "rustc"],
    fast: &["interp", AUTO_COLD, "jit"],
};

/// The modes a case is checked in, in the order its [`Case::tlc`] and [`Case::declines`] name
/// them, as `warpspec check` takes them; `-continue` goes through `warpspec tlc`, which
/// exits as TLC's last raise does
#[derive(Clone, Copy, Debug)]
enum Mode {
    Bfs,
    Dfid,
    Simulate,
    Generate,
    Continue,
}

const MODES: [Mode; 5] = [
    Mode::Bfs,
    Mode::Dfid,
    Mode::Simulate,
    Mode::Generate,
    Mode::Continue,
];

impl Mode {
    fn check_args(self) -> &'static [&'static str] {
        match self {
            Self::Bfs => &[],
            Self::Dfid => &["--dfid", "5"],
            Self::Simulate => &[
                "--simulate",
                "--num-traces",
                "5",
                "--depth",
                "5",
                "--seed",
                "1",
            ],
            Self::Generate => &[
                "--generate",
                "--num-traces",
                "5",
                "--depth",
                "5",
                "--seed",
                "1",
            ],
            Self::Continue => unreachable!("-continue runs through `warpspec tlc`"),
        }
    }
}

/// TLC's answer in one mode
#[derive(Clone, Copy, Debug)]
enum Tlc {
    /// No error
    Ok,
    /// The exit code, the false invariant or property, and the values of `x` along the trace
    Violated(i32, &'static str, &'static [i64]),
    /// The exit code of an error whose message holds this text, and the values of `x` along
    /// the trace
    Error(i32, &'static str, &'static [i64]),
    /// An error checking an initial state, whose message holds this text, and the value of `x`
    /// in that state where TLC names it
    InitError(&'static str, &'static [i64]),
    /// The exit code alone, of `warpspec tlc`, whose output this does not read
    Exit(i32),
}

impl Tlc {
    /// Whether an initial state fails, which the interpreter finds where the compiler declines
    fn fails_initially(self) -> bool {
        matches!(self, Self::InitError(..) | Self::Violated(12, _, &[_]))
    }

    fn code(self) -> i32 {
        match self {
            Self::Ok => 0,
            Self::InitError(..) => 75,
            Self::Violated(code, ..) | Self::Error(code, ..) | Self::Exit(code) => code,
        }
    }
}

struct Case {
    name: &'static str,
    init: &'static str,
    next: &'static str,
    defs: &'static str,
    cfg: &'static str,
    /// TLC's answer in each of [`MODES`]
    tlc: [Tlc; 5],
    /// Generated in BFS and DFID, then distinct and depth, where TLC prints totals
    counts: Option<(u64, u64, u64, u64)>,
    /// States through the first failing behavior, or all five on success
    walked: u64,
    /// Only a forced compiler may decline, except for the global -continue restriction
    declines: [Option<Decline>; 5],
}

const INCOMPLETE_WALK: Option<Decline> = Some(Decline::Generation(
    "compiled walks require safety checks and a complete initial vector without VIEW",
));
const INIT_DECLINES: [Option<Decline>; 5] = [
    None,
    Some(Decline::Runner("incomplete Init batch")),
    INCOMPLETE_WALK,
    INCOMPLETE_WALK,
    None,
];
const DFID: Option<Decline> = Some(Decline::Runner("incomplete depth-first action vector"));
const GENERATE: Option<Decline> = Some(Decline::Runner(
    "generation where a failed build leaves the choices incomplete",
));
const WALK: Option<Decline> = Some(Decline::Generation(
    "this walk requires the interpreter for TLC runtime operations, properties or seeded draws",
));
const NO_CONTINUE: &str = "--continue does not check PROPERTIES as TLC's -continue does";
const PROPERTY: [Option<Decline>; 5] = [
    None,
    None,
    WALK,
    WALK,
    Some(Decline::Generation(NO_CONTINUE)),
];

// initial states: the search stops at the first false invariant, -continue goes on to
// the next state's CONSTRAINT error, whose raise sets its exit code
const INIT_SCAN: Case = Case {
    name: "InitScan",
    init: "x \\in 0..1",
    next: "UNCHANGED x",
    defs: "Inv == x # 0\nC == IF x = 1 THEN Assert(FALSE, \"C-ERR\") ELSE TRUE",
    cfg: "INVARIANT Inv\nCONSTRAINT C\n",
    tlc: [
        Tlc::Violated(12, "Inv", &[0]),
        Tlc::Violated(12, "Inv", &[0]),
        Tlc::Violated(12, "Inv", &[0]),
        Tlc::Violated(12, "Inv", &[0]),
        Tlc::Exit(75),
    ],
    counts: None,
    walked: 2,
    declines: INIT_DECLINES,
};

crate::support::case_tests! {
    /// The answers of TLC faafd17 (`-workers 1`; `-simulate` and `-generate` with
    /// `num=5 -depth 5 -seed 1`; `-dfid 5`) on each case
    every_engine_checks_in_tlcs_order_or_refuses, check_case;
    // initial state: CONSTRAINT before the invariants in the search, after them in simulation
    init_constraint_inv => Case {
        name: "InitConstraintInv",
        init: "x = 0",
        next: "UNCHANGED x",
        defs: "Inv == x # 0\nC == Assert(FALSE, \"C-ERR\")",
        cfg: "INVARIANT Inv\nCONSTRAINT C\n",
        tlc: [
            Tlc::InitError("C-ERR", &[]),
            Tlc::InitError("C-ERR", &[0]),
            Tlc::Violated(12, "Inv", &[0]),
            Tlc::Violated(12, "Inv", &[0]),
            Tlc::Exit(75),
        ],
        counts: Some((1, 1, 0, 1)),
        walked: 1,
        declines: INIT_DECLINES,
    },
    init_scan => INIT_SCAN,
    // successor: CONSTRAINT before ACTION_CONSTRAINT in every mode
    succ_constraint_action => Case {
        name: "SuccConstraintAction",
        init: "x = 0",
        next: "x' = 1",
        defs: concat!(
            "C == IF x = 1 THEN Assert(FALSE, \"C-ERR\") ELSE TRUE\n",
            "A == IF x' = 1 THEN Assert(FALSE, \"A-ERR\") ELSE TRUE"
        ),
        cfg: "CONSTRAINT C\nACTION_CONSTRAINT A\n",
        tlc: [
            Tlc::Error(14, "\"C-ERR\"", &[0, 1]),
            Tlc::Error(255, "\"C-ERR\"", &[0, 1]),
            Tlc::Error(255, "\"C-ERR\"", &[0]),
            Tlc::Error(255, "\"C-ERR\"", &[0]),
            Tlc::Exit(14),
        ],
        counts: Some((2, 3, 1, 1)),
        walked: 2,
        declines: [None, DFID, None, GENERATE, None],
    },
    // successor: a pruned successor skips its ACTION_CONSTRAINT
    pruned_action => Case {
        name: "PrunedAction",
        init: "x = 0",
        next: "x' = 1",
        defs: "C == x = 0\nA == IF x' = 1 THEN Assert(FALSE, \"A-ERR\") ELSE TRUE",
        cfg: "CONSTRAINT C\nACTION_CONSTRAINT A\n",
        tlc: [Tlc::Ok; 5],
        counts: Some((2, 2, 1, 1)),
        walked: 6,
        declines: [None; 5],
    },
    // successor: ACTION_CONSTRAINT before the seen test, so a seen successor raises it
    seen_action => Case {
        name: "SeenAction",
        init: "x = 0",
        next: "x' = x",
        defs: "A == Assert(FALSE, \"A-ERR\")",
        cfg: "ACTION_CONSTRAINT A\n",
        tlc: [
            Tlc::Error(14, "\"A-ERR\"", &[0, 0]),
            Tlc::Error(255, "\"A-ERR\"", &[0, 0]),
            Tlc::Error(255, "\"A-ERR\"", &[0]),
            Tlc::Error(255, "\"A-ERR\"", &[0]),
            Tlc::Exit(14),
        ],
        counts: Some((2, 3, 1, 1)),
        walked: 2,
        declines: [None, DFID, None, GENERATE, None],
    },
    // successor: a pruned successor's invariants are still checked
    pruned_inv => Case {
        name: "PrunedInv",
        init: "x = 0",
        next: "x' = 1",
        defs: "C == x = 0\nInv == x = 0",
        cfg: "CONSTRAINT C\nINVARIANT Inv\n",
        tlc: [
            Tlc::Violated(12, "Inv", &[0, 1]),
            Tlc::Violated(12, "Inv", &[0, 1]),
            Tlc::Violated(12, "Inv", &[0, 1]),
            Tlc::Violated(12, "Inv", &[0, 1]),
            Tlc::Ok,
        ],
        counts: Some((2, 2, 1, 1)),
        walked: 2,
        declines: [None; 5],
    },
    // successor: a seen successor's step is still checked against the action property
    seen_prop => Case {
        name: "SeenProp",
        init: "x = 0",
        next: "x' = 1 - x",
        defs: "Prop == [][x' = 1]_x",
        cfg: "PROPERTY Prop\n",
        tlc: [
            Tlc::Violated(13, "Prop", &[0, 1, 0]),
            Tlc::Violated(13, "Prop", &[0, 1, 0]),
            Tlc::Violated(13, "Prop", &[0, 1, 0]),
            Tlc::Violated(13, "Prop", &[0, 1, 0]),
            Tlc::Ok,
        ],
        counts: Some((3, 4, 2, 2)),
        walked: 3,
        declines: PROPERTY,
    },
    // successor: invariants before action properties in every mode
    inv_prop => Case {
        name: "InvProp",
        init: "x = 0",
        next: "x' = 1",
        defs: "Inv == x = 0\nProp == [][x' = 0]_x",
        cfg: "INVARIANT Inv\nPROPERTY Prop\n",
        tlc: [
            Tlc::Violated(12, "Inv", &[0, 1]),
            Tlc::Violated(12, "Inv", &[0, 1]),
            Tlc::Violated(12, "Inv", &[0, 1]),
            Tlc::Violated(12, "Inv", &[0, 1]),
            Tlc::Ok,
        ],
        counts: Some((2, 2, 2, 2)),
        walked: 2,
        declines: PROPERTY,
    },
    // successor: CONSTRAINT before the invariants in the search, after them in simulation
    inv_constraint => Case {
        name: "InvConstraint",
        init: "x = 0",
        next: "x' = 1",
        defs: concat!(
            "Inv == x = 0\n",
            "C == IF x = 1 THEN Assert(FALSE, \"C-ERR\") ELSE TRUE"
        ),
        cfg: "INVARIANT Inv\nCONSTRAINT C\n",
        tlc: [
            Tlc::Error(14, "\"C-ERR\"", &[0, 1]),
            Tlc::Error(255, "\"C-ERR\"", &[0, 1]),
            Tlc::Violated(12, "Inv", &[0, 1]),
            Tlc::Violated(12, "Inv", &[0, 1]),
            Tlc::Exit(14),
        ],
        counts: Some((2, 3, 1, 1)),
        walked: 2,
        declines: [None, DFID, None, GENERATE, None],
    },
    // successor: CONSTRAINT before the action properties in the search, after them in
    // simulation
    prop_constraint => Case {
        name: "PropConstraint",
        init: "x = 0",
        next: "x' = 1",
        defs: concat!(
            "Prop == [][x' = 0]_x\n",
            "C == IF x = 1 THEN Assert(FALSE, \"C-ERR\") ELSE TRUE"
        ),
        cfg: "PROPERTY Prop\nCONSTRAINT C\n",
        tlc: [
            Tlc::Error(14, "\"C-ERR\"", &[0, 1]),
            Tlc::Error(255, "\"C-ERR\"", &[0, 1]),
            Tlc::Violated(13, "Prop", &[0, 1]),
            Tlc::Violated(13, "Prop", &[0, 1]),
            Tlc::Exit(14),
        ],
        counts: Some((2, 3, 1, 1)),
        walked: 2,
        declines: [None, DFID, WALK, WALK, PROPERTY[4]],
    },
    // successor: an action property's error is the property's failure in simulation (exit
    // 13), traced through the step
    prop_error => Case {
        name: "PropError",
        init: "x = 0",
        next: "x' = 1",
        defs: "Prop == [][IF x' = 1 THEN Assert(FALSE, \"P-ERR\") ELSE TRUE]_x",
        cfg: "PROPERTY Prop\n",
        tlc: [
            Tlc::Error(14, "\"P-ERR\"", &[0, 1]),
            Tlc::Error(13, "\"P-ERR\"", &[0, 1]),
            Tlc::Error(13, "\"P-ERR\"", &[0, 1]),
            Tlc::Error(13, "\"P-ERR\"", &[0, 1]),
            Tlc::Exit(14),
        ],
        counts: Some((2, 3, 2, 2)),
        walked: 2,
        declines: PROPERTY,
    },
    // successor: an action property's error before a CONSTRAINT's in simulation, after it in
    // the search
    prop_error_constraint => Case {
        name: "PropErrorConstraint",
        init: "x = 0",
        next: "x' = 1",
        defs: concat!(
            "Prop == [][IF x' = 1 THEN Assert(FALSE, \"P-ERR\") ELSE TRUE]_x\n",
            "C == IF x = 1 THEN Assert(FALSE, \"C-ERR\") ELSE TRUE"
        ),
        cfg: "PROPERTY Prop\nCONSTRAINT C\n",
        tlc: [
            Tlc::Error(14, "\"C-ERR\"", &[0, 1]),
            Tlc::Error(255, "\"C-ERR\"", &[0, 1]),
            Tlc::Error(13, "\"P-ERR\"", &[0, 1]),
            Tlc::Error(13, "\"P-ERR\"", &[0, 1]),
            Tlc::Exit(14),
        ],
        counts: Some((2, 3, 1, 1)),
        walked: 2,
        declines: [None, DFID, WALK, WALK, PROPERTY[4]],
    },
    // initial state: TLC's -continue reports the false invariant and then the false initial
    // PROPERTY predicate on one state (exit 13), which every engine refuses rather than
    // report the property alone
    init_inv_prop => Case {
        name: "InitInvProp",
        init: "x \\in 0..1",
        next: "UNCHANGED x",
        defs: "Inv == x # 0\nProp == x # 0",
        cfg: "INVARIANT Inv\nPROPERTY Prop\n",
        tlc: [
            Tlc::Violated(12, "Inv", &[0]),
            Tlc::Violated(12, "Inv", &[0]),
            Tlc::Violated(12, "Inv", &[0]),
            Tlc::Violated(12, "Inv", &[0]),
            Tlc::Exit(13),
        ],
        counts: None,
        walked: 2,
        declines: PROPERTY,
    },
}

fn spec(case: &Case) -> (String, String) {
    let Case {
        name,
        init,
        next,
        defs,
        cfg,
        ..
    } = case;
    let tla = format!(
        "---- MODULE {name} ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == {init}\nNext == {next}\n{defs}\n====\n"
    );
    (
        tla,
        format!("INIT Init\nNEXT Next\n{cfg}CHECK_DEADLOCK FALSE\n"),
    )
}

/// Asserts the values of `x` along the trace of report `v` are `xs`, where no trace is none
fn assert_trace(at: &str, v: &Value, xs: &[i64]) {
    let trace: Vec<Value> = v["trace"]
        .as_array()
        .map(|t| t.iter().map(|s| s["vars"]["x"].clone()).collect())
        .unwrap_or_default();
    let want: Vec<Value> = xs.iter().map(|&x| Value::from(x)).collect();
    assert_eq!(trace, want, "{at}: {v}");
}

/// The interpreter has no compact or spilled search. Cold auto selects a compiled
/// backend for those modes, including when the property hits a compiled trap
fn pruned_runs(tla: &str, cfg: &str, mut verify: impl FnMut(&str, bool, Option<i32>, &Value)) {
    use crate::support::arg;
    let dir = tempfile::tempdir().unwrap();
    let (spec, conf) = write_spec(dir.path(), "M", tla, cfg);
    for backend in BACKENDS {
        let spill = dir.path().join(backend);
        let compact = ["--compact", "16"];
        let spilled = [&compact[..], &["--spill", arg(&spill), "--spill-ram", "0"]].concat();
        for (mode, flags) in [
            ("exact", &[][..]),
            ("compact", &compact[..]),
            ("spill", &spilled[..]),
        ] {
            let at = format!("{backend} {mode}: {cfg}");
            let args = flags.iter().map(|s| s.to_string()).collect::<Vec<_>>();
            let (code, v) = check(&spec, &conf, backend, &args);
            if backend == "interp" && !flags.is_empty() {
                assert_eq!(code, Some(1), "{at}: {v}");
                assert_eq!(v["result"], "stopped", "{at}: {v}");
                assert_eq!(v["error"]["reason"], "unsupported", "{at}: {v}");
                assert!(v["stats"].is_null() && v["trace"].is_null(), "{at}: {v}");
            } else {
                let compiled = !matches!(backend, "interp" | AUTO_COLD) || !flags.is_empty();
                verify(&at, compiled, code, &v);
            }
        }
    }
}

crate::support::case_tests! {
    /// The first failed conjunct in configuration order sets the exit and the trace
    pruned_action_properties, check_pruned_property;
    division_by_zero => (10, "ModP", 255, "ModP"),
    assertion => (8, "AssertP", 14, "AssertP"),
    outside_domain => (8, "CoreP", 75, "CoreP"),
    unassigned_prime => (8, "UndefinedP", 75, "UndefinedP"),
    violation => (8, "FalseP", 13, "FalseP"),
    module_before_assert => (8, "ModP AssertP", 255, "ModP"),
    assert_before_module => (8, "AssertP ModP", 14, "AssertP"),
    core_before_false => (8, "CoreP FalseP", 75, "CoreP"),
    false_before_core => (8, "FalseP CoreP", 13, "FalseP"),
    second_module => (8, "OkP ModP", 255, "ModP"),
}

fn check_pruned_property((bound, props, exit, name): (u64, &str, i32, &str)) {
    let tla = format!(
        r#"---- MODULE M ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == x' = x + 1
C == x < {bound}
ModP == [][1 \div ({bound} - x') >= 0]_x
AssertP == [][Assert(x' < {bound}, "pruned")]_x
CoreP == [][([i \in 1..7 |-> i])[x'] > 0]_x
UndefinedP == [][x' < 8 \/ ENABLED (x' > 0)]_x
FalseP == [][x' < {bound}]_x
OkP == [][x' > 0]_x
====
"#
    );
    let cfg = format!("INIT Init\nNEXT Next\nCONSTRAINT C\nPROPERTY {props}\n");
    pruned_runs(&tla, &cfg, |at, _, code, v| {
        assert_eq!(code, Some(exit), "{at}: {v}");
        let (result, kind) = match exit {
            13 => ("violation", "action"),
            14 => ("error", "action_property_assert"),
            75 | 255 => ("error", "action_property_evaluation"),
            _ => unreachable!(),
        };
        assert_eq!(v["result"], result, "{at}: {v}");
        assert_eq!(v[result]["kind"], kind, "{at}: {v}");
        assert_eq!(v[result]["property"], name, "{at}: {v}");
        assert_eq!(stopped_counts(v), (bound, bound + 1, bound), "{at}: {v}");
        assert_trace(at, v, &(0..=bound as i64).collect::<Vec<_>>());
        assert_eq!(v["trace"][bound as usize]["pruned"], true, "{at}: {v}");
    });
}

/// The property asks a held product for its member in a step the CONSTRAINT prunes
#[test]
fn pruned_action_property_trap_is_not_a_tlc_error() {
    use crate::support::{Tlc as Report, assert_report};
    let tla = r#"---- MODULE M ----
EXTENDS Naturals
VARIABLE x, f
Init == x = 0 /\ f = ({1} \X {2})
Next == x' = (x + 1) % 6 /\ f' = IF x = 5 THEN {} ELSE f
C == x < 3
P == [][x' # 3 \/ <<1, 2>> \in f']_x
====
"#;
    let cfg = "INIT Init\nNEXT Next\nCONSTRAINT C\nPROPERTY P\n";
    pruned_runs(tla, cfg, |at, _, code, v| {
        assert_report(at, code, v.clone(), &Report::Passed((3, 4, 3)));
    });
}

/// A pruned step still raises the first false Assert, not a generic evaluation error
#[test]
fn pruned_action_property_preserves_the_first_assert() {
    let dir = tempfile::tempdir().unwrap();
    check_all_modes(
        dir.path(),
        "PrunedChecksOrder",
        include_str!("../../specs/regress/PrunedChecksOrder.tla"),
        include_str!("../../specs/regress/PrunedChecksOrder.cfg"),
        |at, code, v| {
            assert_eq!(code, Some(14), "{at}: {v}");
            assert_eq!(v["result"], "error", "{at}: {v}");
            assert_eq!(v["error"]["kind"], "action_property_assert", "{at}: {v}");
            assert_eq!(v["error"]["property"], "Prop", "{at}: {v}");
            assert_eq!(
                v["error"]["message"].as_str().unwrap().lines().last(),
                Some(r#""first""#),
                "{at}: {v}"
            );
            assert_eq!(stopped_counts(v), (1, 3, 1), "{at}: {v}");
            assert_trace(at, v, &[0, 1]);
            assert_eq!(v["trace"][1]["pruned"], true, "{at}: {v}");
        },
    );
}

/// Asserts `warpspec check`'s report `v`, exiting `code`, is TLC's answer `want`
fn assert_tlc(at: &str, mode: Mode, want: Tlc, case: &Case, code: Option<i32>, v: &Value) {
    assert_eq!(code, Some(want.code()), "{at}: {v}");
    match want {
        Tlc::Ok => {
            assert_eq!(v["result"], "ok", "{at}: {v}");
            assert!(
                v["error"].is_null() && v["violation"].is_null() && v["trace"].is_null(),
                "{at}: {v}"
            );
        }
        Tlc::Violated(_, property, xs) => {
            assert_eq!(v["violation"]["property"], property, "{at}: {v}");
            assert_trace(at, v, xs);
        }
        Tlc::Error(_, needle, xs) => {
            let kind = match needle {
                "\"P-ERR\"" => {
                    assert_eq!(v["error"]["property"], "Prop", "{at}: {v}");
                    "action_property_assert"
                }
                _ => "assert",
            };
            assert_eq!(v["error"]["kind"], kind, "{at}: {v}");
            let message = v["error"]["message"].as_str().unwrap_or("");
            assert!(message.contains(needle), "{at}: {v}");
            assert_trace(at, v, xs);
        }
        Tlc::InitError(needle, xs) => {
            assert_eq!(v["error"]["kind"], "init_evaluation", "{at}: {v}");
            let message = v["error"]["message"].as_str().unwrap_or("");
            assert!(
                message.contains("Assert") && message.contains(needle),
                "{at}: {v}"
            );
            assert_trace(at, v, xs);
        }
        Tlc::Exit(_) => unreachable!("{at}: `warpspec check` gives a report to read"),
    }
    match mode {
        Mode::Bfs | Mode::Dfid => {
            let totals = crate::support::stop_totals(v);
            if let Some((bfs, dfid, distinct, depth)) = case.counts {
                let generated = if matches!(mode, Mode::Bfs) { bfs } else { dfid };
                assert_eq!(totals["generated"], generated, "{at}: {v}");
                assert_eq!(totals["distinct"], distinct, "{at}: {v}");
                assert_eq!(totals["depth"], depth, "{at}: {v}");
            } else {
                assert!(totals.is_null(), "{at}: {v}");
            }
        }
        Mode::Simulate | Mode::Generate => {
            assert_eq!(
                v["simulation"]["states_generated"], case.walked,
                "{at}: {v}"
            );
        }
        Mode::Continue => unreachable!(),
    }
}

fn check_case(case: Case) {
    let dir = tempfile::tempdir().expect("temp dir");
    let d: &Path = dir.path();
    let (tla, cfg) = spec(&case);
    let (p, c) = write_spec(d, case.name, &tla, &cfg);
    for (m, mode) in MODES.into_iter().enumerate() {
        for backend in BACKENDS {
            let at = format!("{} {mode:?} on {backend}", case.name);
            let decline = case.declines[m];
            if let Mode::Continue = mode {
                let (code, text) = tlc(d, backend, &["-continue", case.name]);
                let refusal = match decline {
                    Some(Decline::Generation(NO_CONTINUE)) => Some(NO_CONTINUE),
                    Some(Decline::Generation(reason)) if forces_compiled(backend) => Some(reason),
                    _ => None,
                };
                if let Some(reason) = refusal {
                    assert_eq!(code, Some(1), "{at}: {text}");
                    assert!(text.contains(reason), "{at}: {text}");
                    let (code, v) = check(&p, &c, backend, &["--continue".into()]);
                    assert_declined(&at, code, &v, Decline::Generation(reason));
                } else {
                    assert_eq!(code, Some(case.tlc[m].code()), "{at}: {text}");
                }
                continue;
            }
            let extra: Vec<String> = mode.check_args().iter().map(|a| a.to_string()).collect();
            let (code, v) = check(&p, &c, backend, &extra);
            let why = decline.filter(|_| forces_compiled(backend));
            let answered = case.tlc[m].fails_initially() && leaves_initial_open(&v);
            match why {
                Some(why) if !answered => assert_declined(&at, code, &v, why),
                Some(why) => {
                    assert_tlc(&at, mode, case.tlc[m], &case, code, &v);
                    assert_decline_noted(&at, &v, why);
                }
                None => assert_tlc(&at, mode, case.tlc[m], &case, code, &v),
            }
        }
    }
}

/// Both `warpspec check --continue` and `warpspec tlc -continue` exit with TLC's Init stop
/// (here the CONSTRAINT error on the second initial state, exit 75) while keeping the earlier
/// false initial invariant in `violations`
#[test]
fn check_continue_ranks_where_tlc_continue_takes_the_last_raise() {
    let case = &INIT_SCAN;
    assert_eq!(case.name, "InitScan");
    let dir = tempfile::tempdir().expect("temp dir");
    let (tla, cfg) = spec(case);
    let (p, c) = write_spec(dir.path(), case.name, &tla, &cfg);
    for backend in BACKENDS {
        let (code, v) = check(&p, &c, backend, &["--continue".to_string()]);
        assert_eq!(code, Some(75), "{backend}: {v}");
        assert_eq!(stopped_counts(&v), (1, 2, 1));
        assert_eq!(crate::support::stop_totals(&v)["queue"], 1);
        assert!(v["trace"].is_null());
        assert_trace(backend, &v["violations"][0], &[0]);
        assert_eq!(v["error"]["kind"], "init_evaluation", "{backend}: {v}");
        assert_eq!(v["violations"][0]["kind"], "invariant", "{backend}: {v}");
        assert_eq!(v["violations"][0]["name"], "Inv", "{backend}: {v}");
        let (code, text) = tlc(dir.path(), backend, &["-continue", case.name]);
        assert_eq!(code, Some(75), "{backend}: {text}");
    }
}
