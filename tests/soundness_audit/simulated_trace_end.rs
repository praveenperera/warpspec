//! Where the counterexample of TLC's simulator ends. `SimulationWorker.getTrace` drops the
//! stuttering steps of the behavior before it reports a failure, so it compares each state with
//! the one before it. Values of different kinds do not compare, and that error then replaces
//! the failure, unless another variable that differs comes first in SANY's `Hashtable`, which
//! decides too late for an answer. Otherwise the simulator prints each row and fingerprints its
//! state, or the
//! ALIAS's record of it, which no search did before. Either error leaves the simulator with exit
//! 255 and neither that row, a later one nor a POSTCONDITION (TLC 2026.11.28)

use serde_json::{Value, json};

use crate::support::{Run, assert_refused, check_runs};

const RUNS: [Run; 3] = [Run::Interp, Run::AutoCold, Run::Jit];
const WALK: [&str; 5] = ["--simulate", "--num-traces", "3", "--depth", "7"];

const KEPT: &str = "INVARIANT Inv";
const PRUNED: &str = "CONSTRAINT Few\nINVARIANT Inv";

const DEFS: &str = "Few == y < 4\n\
    Inv == y # 4\n\
    Zero == y # 0\n\
    Act == [][y' # 4]_<<x, y>>\n\
    Raises == IF y = 4 THEN <<1>>[2] = 1 ELSE TRUE\n\
    RaisesAct == [][IF y' = 4 THEN <<1>>[2] = 1 ELSE TRUE]_<<x, y>>\n\
    Live == <>(y = 2)\n\
    LiveBad == <>(y = 99)";

/// How TLC ends the walk
#[derive(Clone, Copy, Debug)]
enum End {
    /// With every row of the failed behavior and the failure's exit
    Whole { exit: i32, rows: usize },
    /// With exit 255 and the rows up to the failing step, whose states do not compare
    Untraceable { rows: usize },
    /// As [`End::Untraceable`] or with the failure, by the order in which SANY's `Hashtable`
    /// holds the variables, so every engine refuses the trace
    OrderTold,
    /// With exit 255 and the rows before the one it could not print
    Cut { rows: usize },
}

/// A walk that counts `y` up from 0 and sets `x`, which starts as `first`, to `last` on the step
/// to 4
struct Walk<'a> {
    first: &'a str,
    last: &'a str,
    defs: &'a str,
    cfg: &'a str,
    end: End,
    /// Whether the forced JIT stops, which keeps no such value
    jit_stops: bool,
}

impl<'a> Walk<'a> {
    fn new(first: &'a str, last: &'a str, cfg: &'a str, end: End) -> Self {
        Self {
            first,
            last,
            defs: "",
            cfg,
            end,
            jit_stops: false,
        }
    }

    fn defs(self, defs: &'a str) -> Self {
        Self { defs, ..self }
    }

    fn jit_stops(self) -> Self {
        Self {
            jit_stops: true,
            ..self
        }
    }

    fn check(&self) {
        let Self {
            first, last, defs, ..
        } = self;
        for next in [
            format!("y < 6 /\\ y' = y + 1 /\\ x' = IF y = 3 THEN {last} ELSE x"),
            format!("x' = (IF y = 3 THEN {last} ELSE x) /\\ y < 6 /\\ y' = y + 1"),
        ] {
            for variables in ["x, y", "y, x"] {
                let tla = format!(
                    "---- MODULE M ----\n\
                     EXTENDS Integers, Sequences, TLC\n\
                     VARIABLES {variables}\n\
                     Init == x = {first} /\\ y = 0\n\
                     Next == {next}\n\
                     {DEFS}\n{defs}\n====\n"
                );
                self.check_model(&tla);
            }
        }
    }

    fn check_model(&self, tla: &str) {
        let cfg = format!("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n{}", self.cfg);
        for (run, code, v) in check_runs(&RUNS, tla, &cfg, &[], &WALK) {
            let at = format!("{} on {run:?}: {v}\n{tla}", self.cfg);
            if self.jit_stops && run == Run::Jit {
                assert_refused(&at, code, &v, "generation");
                continue;
            }
            if matches!(self.end, End::OrderTold) {
                assert_eq!(code, Some(1), "{at}");
                assert_eq!(v["result"], "stopped", "{at}");
                let message = v["error"]["message"].as_str().unwrap_or_default();
                assert!(message.contains("SANY's internal variable order"), "{at}");
                assert!(v["trace"].is_null() && v["violation"].is_null(), "{at}");
                continue;
            }
            let (exit, rows, unshown) = match self.end {
                End::OrderTold => unreachable!("handled above"),
                End::Whole { exit, rows } => (exit, rows, Value::Null),
                End::Untraceable { rows } => (255, rows, Value::Null),
                End::Cut { rows } => (255, rows, json!("error")),
            };
            assert_eq!(code, Some(exit), "{at}");
            assert_eq!(v["trace_unshown"], unshown, "{at}");
            let shown = v["trace"].as_array().map_or(&[][..], Vec::as_slice);
            assert_eq!(shown.len(), rows, "{at}");
            if !self.cfg.contains("ALIAS") {
                for (k, row) in shown.iter().enumerate() {
                    assert_eq!(row["vars"]["y"], k, "{at}");
                }
            }
        }
    }
}

/// Each failure of a step to a value of another kind, which changes no other variable
#[test]
fn a_step_to_another_kind_of_value_replaces_the_failure() {
    for (first, last) in [
        ("0", "Nat"),
        ("0", "SUBSET (1..2)"),
        ("0", "SUBSET (1..32)"),
        ("0", "{1, TRUE}"),
        ("0", "\"a\""),
        ("{}", "Nat"),
        ("{}", "SUBSET (1..32)"),
        ("{5, 6}", "{1, TRUE}"),
        ("<<{}>>", "<<SUBSET (1..32)>>"),
    ] {
        for (cfg, rows) in [
            ("INVARIANT Inv", 1),
            ("CONSTRAINT Few\nINVARIANT Inv", 1),
            ("CONSTRAINT Few\nINVARIANT Raises", 1),
        ] {
            let tla = format!(
                "---- MODULE M ----\n\
                 EXTENDS Integers, Sequences, TLC\n\
                 VARIABLES x, y\n\
                 Init == x = {first} /\\ y = 0\n\
                 Next == x' = {last} /\\ y' = y\n\
                 Few == TLCGet(\"level\") < 2\n\
                 Inv == TLCGet(\"level\") # 2\n\
                 Raises == IF TLCGet(\"level\") = 2 THEN <<1>>[2] = 1 ELSE TRUE\n====\n"
            );
            Walk::new(first, last, cfg, End::Untraceable { rows }).check_model(&tla);
        }
    }
}

/// The step changes `y` too, and TLC compares whichever variable SANY's `Hashtable` gives
/// first. A constraint's error needs no comparison, as its trace ends before the successor
#[test]
fn a_step_that_changes_another_variable_too_is_refused() {
    for last in ["Nat", "SUBSET (1..2)", "SUBSET (1..32)", "{1, TRUE}", "\"a\""] {
        for cfg in [
            KEPT,
            PRUNED,
            "CONSTRAINT Few\nPROPERTY Act",
            "CONSTRAINT Few\nINVARIANT Raises",
            "CONSTRAINT Few\nPROPERTY RaisesAct",
        ] {
            Walk::new("0", last, cfg, End::OrderTold).check();
        }
        Walk::new("0", last, "CONSTRAINT Raises", End::Untraceable { rows: 4 }).check();
    }
    Walk::new("<<{}>>", "<<SUBSET (1..32)>>", KEPT, End::OrderTold).check();
}

/// The steps before compare, so the failure keeps its exit and the rows show whole
#[test]
fn a_step_that_compares_keeps_its_failure() {
    for (first, last) in [
        ("0", "1"),
        ("{}", "SUBSET (1..2)"),
        ("<<1, 2>>", "<<3, {4}>>"),
    ] {
        for (cfg, exit) in [
            (KEPT, 12),
            (PRUNED, 12),
            ("CONSTRAINT Few\nPROPERTY Act", 13),
        ] {
            Walk::new(first, last, cfg, End::Whole { exit, rows: 5 }).check();
        }
    }
}

/// Values that differ before the part of another kind compare, and the row raises as the
/// simulator fingerprints it
#[test]
fn a_row_the_simulator_cannot_fingerprint_ends_the_rows() {
    for (first, last) in [
        ("<<1>>", "<<1, SUBSET Nat>>"),
        ("<<1, 2>>", "<<3, SUBSET Nat>>"),
        ("[a |-> 1, b |-> 2]", "[a |-> 2, b |-> SUBSET Nat]"),
    ] {
        Walk::new(first, last, KEPT, End::Cut { rows: 4 }).check();
    }
    for first in ["Nat", "{1, TRUE}"] {
        for cfg in [KEPT, "PROPERTY Live", "PROPERTY LiveBad"] {
            Walk::new(first, "x", cfg, End::Cut { rows: 0 }).check();
        }
    }
    Walk::new("Int", "Nat", KEPT, End::Cut { rows: 0 }).check();
}

/// A record that assigns every variable stands for the state, and another record does not.
/// The step to another kind is found before any record is made
#[test]
fn an_alias_record_is_fingerprinted_in_place_of_its_state() {
    const SHOWN: &str = "INVARIANT Inv\nALIAS Al";
    let whole = End::Whole { exit: 12, rows: 5 };
    for (first, last, defs, end) in [
        (
            "0",
            "0",
            "Al == [y |-> y, s |-> IF y = 2 THEN Nat ELSE {}]",
            whole,
        ),
        (
            "0",
            "0",
            "Al == [y |-> y, s |-> IF y = 2 THEN SUBSET (1..32) ELSE {}]",
            whole,
        ),
        ("Int", "Nat", "Al == [y |-> y]", whole),
        ("Nat", "x", "Al == [y |-> y, x |-> 1]", whole),
        (
            "0",
            "0",
            "Al == [y |-> y, x |-> IF y = 2 THEN Nat ELSE {}]",
            End::Cut { rows: 2 },
        ),
        // the text raises before the fingerprint does
        (
            "0",
            "0",
            "Al == [y |-> y, s |-> IF y = 2 THEN {1, TRUE} ELSE {}]",
            End::Cut { rows: 2 },
        ),
        // TLC shows the state where the record raises
        (
            "0",
            "0",
            "Al == [y |-> y, x |-> IF y = 2 THEN <<1>>[2] ELSE 1]",
            whole,
        ),
        ("Nat", "x", "Al == [y |-> <<1>>[2]]", End::Cut { rows: 0 }),
        (
            "{}",
            "{1, TRUE}",
            "Al == [y |-> y]",
            End::OrderTold,
        ),
    ] {
        Walk::new(first, last, SHOWN, end).defs(defs).check();
    }
}

/// The error leaves the simulator before it reads the POSTCONDITION
#[test]
fn a_cut_row_leaves_no_postcondition_to_check() {
    const POST: &str = "INVARIANT Inv\nPOSTCONDITION Post";
    for (first, rows, exit, read) in [("Nat", 0, 255, false), ("0", 5, 12, true)] {
        let tla = format!(
            "---- MODULE M ----\n\
             EXTENDS Integers, Sequences, TLC\n\
             VARIABLES x, y\n\
             Init == x = {first} /\\ y = 0\n\
             Next == y < 6 /\\ y' = y + 1 /\\ x' = x\n\
             Inv == y # 4\n\
             Post == PrintT(\"posted\") /\\ TLCGet(\"level\") = 0\n====\n"
        );
        let cfg = format!("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n{POST}");
        for (run, code, v) in check_runs(&RUNS, &tla, &cfg, &[], &WALK) {
            let at = format!("{first} on {run:?}: {v}");
            assert_eq!(code, Some(exit), "{at}");
            assert_eq!(v["trace"].as_array().map_or(0, Vec::len), rows, "{at}");
            assert_eq!(v.to_string().contains("posted"), read, "{at}");
        }
    }
}
