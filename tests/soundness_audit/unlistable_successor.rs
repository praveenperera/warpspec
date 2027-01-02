//! A successor whose variable holds a set TLC cannot list, such as `SUBSET (1..32)` or `Nat`.
//! TLC counts the successor, asks its constraints, and fails only as it lists the variable to
//! fingerprint the state (TLC 2026.11.28). Generated code once had no form for such a value
//! and stopped on the whole model, a constraint that prunes the successor included

use serde_json::{Value, json};

use crate::support::{Run, assert_refused, check_runs, totals};

/// A model over `n`, which counts up to 4, and `x`, which is 0 up to the step to 4
struct Case<'a> {
    what: &'a str,
    /// The value `x` takes on the step to 4
    last: &'a str,
    defs: &'a str,
    cfg: &'a str,
    want: Want<'a>,
    runs: &'a [Run],
}

/// What a run answers, always with (generated, distinct, depth) and the trace's values of `n`
#[derive(Clone, Copy)]
enum Want<'a> {
    Passes,
    /// Exit 75 as TLC fails to list the successor, with this in the message
    Unlisted(&'a str),
    /// Exit 75 with this message before TLC counts the successor
    Uncounted(&'a str),
    /// This check is violated on the pruned successor, with this exit code
    Violated(i32, &'a str),
    /// This check raises on the pruned successor, which generated code cannot show it
    Raises(&'a str),
}

/// Every run but the rustc runner, which builds a crate for each model and lowers the same
/// program as the JIT
const QUICK: [Run; 6] = [
    Run::Interp,
    Run::AutoCold,
    Run::Jit,
    Run::JitCompact,
    Run::JitSpill,
    Run::AutoWarm,
];

const SUBSET_32: &str = "SUBSET (1..32)";

impl<'a> Case<'a> {
    fn new(what: &'a str, last: &'a str, want: Want<'a>) -> Self {
        Self {
            what,
            last,
            defs: "",
            cfg: "INIT Init\nNEXT Next",
            want,
            runs: &QUICK,
        }
    }

    /// The step to 4 assigns `x` `SUBSET (1..32)`
    fn subset(what: &'a str, defs: &'a str, cfg: &'a str, want: Want<'a>) -> Self {
        Self {
            what,
            last: SUBSET_32,
            defs,
            cfg,
            want,
            runs: &QUICK,
        }
    }

    /// Also on the rustc runner
    fn on_rustc(self, rustc: bool) -> Self {
        let runs = if rustc { &Run::ALL[..] } else { &QUICK };
        Self { runs, ..self }
    }

    fn check(&self) {
        let Self {
            what,
            last,
            defs,
            cfg,
            want,
            runs,
        } = self;
        let tla = format!(
            "---- MODULE M ----\n\
             EXTENDS Integers, Sequences, FiniteSets, TLC\n\
             VARIABLES n, x\n\
             vars == <<n, x>>\n\
             Id(s) == s\n\
             Init == n = 0 /\\ x = 0\n\
             Next == n < 4 /\\ n' = n + 1 /\\ x' = IF n = 3 THEN {last} ELSE x\n\
             Spec == Init /\\ [][Next]_vars\n\
             {defs}\n====\n"
        );
        for (run, code, v) in check_runs(runs, &tla, cfg, &[], &[]) {
            let at = format!("{what} on {run:?}: {v}");
            if matches!(want, Want::Raises(_)) && !interprets(run) {
                assert_refused(&at, code, &v, "runner");
                continue;
            }
            let (exit, generated, last) = match *want {
                Want::Passes => (0, 5, None),
                Want::Unlisted(_) => (75, 5, Some(3)),
                Want::Uncounted(_) => (75, 4, Some(3)),
                // TLC prints no row for a state it cannot fingerprint
                Want::Violated(exit, _) => (exit, 5, Some(3)),
                Want::Raises(_) => (75, 5, Some(3)),
            };
            assert_eq!(code, Some(exit), "{at}");
            assert_eq!(counts(&v), (generated, 4, 4), "{at}");
            assert_eq!(trace(&v), behavior(last), "{at}");
            assert_eq!(v["prints"], json!([]), "{at}");
            match *want {
                Want::Passes => assert_eq!(v["result"], "ok", "{at}"),
                Want::Unlisted(message) | Want::Uncounted(message) => {
                    assert_eq!(v["error"]["kind"], "next_evaluation", "{at}");
                    let said = v["error"]["message"].as_str().unwrap_or_default();
                    assert!(said.contains(message), "{at}");
                }
                Want::Violated(_, check) => {
                    assert_eq!(v["violation"]["property"], check, "{at}");
                }
                Want::Raises(kind) => assert_eq!(v["error"]["kind"], kind, "{at}"),
            }
        }
    }
}

/// Whether `run` may leave the model to the interpreter
fn interprets(run: Run) -> bool {
    match run {
        Run::Interp | Run::AutoCold | Run::AutoWarm => true,
        Run::Jit | Run::JitCompact | Run::JitSpill | Run::Rustc => false,
    }
}

fn counts(v: &Value) -> (u64, u64, u64) {
    let of = |k: &str| totals(v)[k].as_u64().unwrap_or_else(|| panic!("{k}: {v}"));
    (of("generated"), of("distinct"), of("depth"))
}

fn trace(v: &Value) -> Vec<Value> {
    (v["trace"].as_array().into_iter().flatten())
        .map(|s| s["vars"].clone())
        .collect()
}

/// The states up to the one where `n` is `last`
fn behavior(last: Option<u64>) -> Vec<Value> {
    (0..last.map_or(0, |n| n + 1))
        .map(|n| match n {
            4 => json!({"n": n, "x": SUBSET_32}),
            _ => json!({"n": n, "x": 0}),
        })
        .collect()
}

#[test]
fn a_kept_successor_fails_from_31_elements_on() {
    for size in [31, 32, 62, 63, 64, 65] {
        let (set, error) = (
            format!("SUBSET (1..{size})"),
            format!("elements in SUBSET (1..{size})"),
        );
        Case::new(&set, &set, Want::Unlisted(&error))
            .on_rustc(size == 32)
            .check();
    }
}

#[test]
fn each_part_of_a_value_is_listed() {
    let too_big = Want::Unlisted("Overflow when computing the number of elements in SUBSET");
    for (last, want) in [
        ("SUBSET SUBSET (1..6)", too_big),
        ("{SUBSET (1..32)}", too_big),
        ("[a |-> 1, b |-> SUBSET (1..32)]", too_big),
        ("LET y == Id(SUBSET (1..32)) IN y", too_big),
        ("<<1, Nat>>", Want::Unlisted("contains Nat")),
        ("Int", Want::Unlisted("contains Int")),
        ("STRING", Want::Unlisted("contains STRING")),
        ("Seq({1})", Want::Unlisted("contains Seq({1})")),
        ("0..2147483647", Want::Unlisted("0..2147483647")),
        // a part TLC lists as it builds the value fails before TLC counts the successor
        (
            "[a |-> SUBSET (1..32), b |-> <<1>>[n]]",
            Want::Uncounted("index 3 of tuple"),
        ),
    ] {
        Case::new(last, last, want).check();
    }
}

#[test]
fn a_constraint_prunes_the_successor_before_it_is_listed() {
    const BFS: &str = "INIT Init\nNEXT Next\nCONSTRAINT Few";
    let with = |check: &str| format!("SPECIFICATION Spec\nCONSTRAINT Few\n{check}");
    for (what, defs, cfg, want) in [
        ("pruned", "Few == n < 4", BFS.to_string(), Want::Passes),
        (
            "pruned by its step",
            "Few == n' < 4",
            "INIT Init\nNEXT Next\nACTION_CONSTRAINT Few".to_string(),
            Want::Passes,
        ),
        (
            "kept",
            "Few == n < 5",
            BFS.to_string(),
            Want::Unlisted(SUBSET_32),
        ),
        // TLC asks the invariants and action properties of a pruned successor too
        (
            "an invariant that holds",
            "Few == n < 4\nInv == n < 9",
            with("INVARIANT Inv"),
            Want::Passes,
        ),
        (
            "an invariant that fails",
            "Few == n < 4\nInv == n < 4",
            with("INVARIANT Inv"),
            Want::Violated(12, "Inv"),
        ),
        (
            "a property that fails",
            "Few == n < 4\nProp == [][n' < 4]_n",
            with("PROPERTY Prop"),
            Want::Violated(13, "Prop"),
        ),
    ] {
        let rustc = matches!(want, Want::Violated(12, _)) || what == "pruned";
        Case::subset(what, defs, &cfg, want).on_rustc(rustc).check();
    }
}

/// Generated code keeps the parent's value of `x` in the pruned state, where `x = 0` holds and
/// would hide TLC's error, so a check that may read `x` stops it
#[test]
fn a_check_that_reads_the_set_raises_on_a_pruned_successor() {
    for (what, defs, check, kind) in [
        ("at once", "Inv == x = 0", "INVARIANT Inv", "evaluation"),
        (
            "behind a guard",
            "Inv == n < 4 \\/ x = 0",
            "INVARIANT Inv",
            "evaluation",
        ),
        (
            "on the step",
            "Prop == [][x' = x]_n",
            "PROPERTY Prop",
            "action_property_evaluation",
        ),
    ] {
        let defs = format!("Few == n < 4\n{defs}");
        let cfg = format!("SPECIFICATION Spec\nCONSTRAINT Few\n{check}");
        Case::subset(what, &defs, &cfg, Want::Raises(kind))
            .on_rustc(what == "behind a guard")
            .check();
    }
}

/// TLC lists the value before it asks the invariants of a successor it keeps
#[test]
fn no_invariant_is_asked_of_the_successor() {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv";
    Case::subset(
        "a false invariant",
        "Inv == n < 4",
        cfg,
        Want::Unlisted(SUBSET_32),
    )
    .check();
    // generated code is granted no print, so only the runs that may interpret answer
    let tla = "---- MODULE M ----\n\
               EXTENDS Integers, TLC\n\
               VARIABLES n, x\n\
               Init == n = 0 /\\ x = 0\n\
               Next == n < 4 /\\ n' = n + 1 /\\ x' = IF n = 3 THEN SUBSET (1..32) ELSE x\n\
               Inv == PrintT(n)\n====\n";
    for (run, code, v) in check_runs(&QUICK, tla, cfg, &[], &[]) {
        let at = format!("{run:?}: {v}");
        if !interprets(run) {
            assert_refused(&at, code, &v, "generation");
            continue;
        }
        assert_eq!(code, Some(75), "{at}");
        assert_eq!(counts(&v), (5, 4, 4), "{at}");
        assert_eq!(trace(&v), behavior(Some(3)), "{at}");
        assert_eq!(v["prints"], json!(["0", "1", "2", "3"]), "{at}");
    }
}

/// `ENABLED` and `CHOOSE` fingerprint no state and list no set here
#[test]
fn a_witness_or_a_choice_lists_nothing() {
    for (what, next) in [
        (
            "ENABLED",
            "n' = n + 1 /\\ x' = x /\\ ENABLED (x' = SUBSET (1..32) /\\ n' = 0)",
        ),
        (
            "CHOOSE",
            "n' = n + 1 /\\ x' = CHOOSE s \\in SUBSET (1..64) : 2 \\in s",
        ),
    ] {
        let tla = format!(
            "---- MODULE M ----\n\
             EXTENDS Integers\n\
             VARIABLES n, x\n\
             Init == n = 0 /\\ x = {{2}}\n\
             Next == n < 3 /\\ {next}\n====\n"
        );
        let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE";
        for (run, code, v) in check_runs(&Run::ALL, &tla, cfg, &[], &[]) {
            let at = format!("{what} on {run:?}: {v}");
            assert_eq!(code, Some(0), "{at}");
            assert_eq!(counts(&v), (4, 4, 4), "{at}");
        }
    }
}

/// `TLCEval` lists a `SUBSET` by its 32-bit size and grows a list for a set built over one.
/// The interpreter once refused both as too large for itself
#[test]
fn tlceval_of_a_set_too_large_to_list_is_tlcs_error() {
    let grown = "Attempted to construct a set with too many elements (>1000000)";
    for (set, message) in [
        (SUBSET_32, "elements in SUBSET (1..32)"),
        ("SUBSET (1..70)", "elements in SUBSET (1..70)"),
        ("[a : SUBSET (1..32)]", grown),
        ("[1..90 -> BOOLEAN]", grown),
    ] {
        let tla = format!(
            "---- MODULE M ----\n\
             EXTENDS Integers, TLC\n\
             VARIABLE x\n\
             Init == x = 0\n\
             Next == x = 0 /\\ x' = IF TLCEval({set}) = {{}} THEN 1 ELSE 2\n====\n"
        );
        for (run, code, v) in check_runs(&QUICK, &tla, "INIT Init\nNEXT Next", &[], &[]) {
            let at = format!("{set} on {run:?}: {v}");
            if !interprets(run) {
                assert_eq!((code, &v["result"]), (Some(1), &json!("stopped")), "{at}");
                continue;
            }
            assert_eq!(code, Some(75), "{at}");
            assert_eq!(counts(&v), (1, 1, 1), "{at}");
            assert_eq!(trace(&v), [json!({"x": 0})], "{at}");
            let said = v["error"]["message"].as_str().unwrap_or_default();
            assert!(said.contains(message), "{at}");
        }
    }
}
