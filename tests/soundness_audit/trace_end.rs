//! Where TLC's counterexample ends. `StatePrinter.printInvariantViolationStateTraceState` writes
//! a state's text and then fingerprints the state before it prints the row. A successor no
//! search kept, such as one a CONSTRAINT pruned, was not fingerprinted before, and neither was
//! an ALIAS's record, so either can raise there. TLC then prints neither that row nor a later
//! one and keeps the verdict, the exit code and the counts (TLC 2026.11.28)

use serde_json::{Value, json};

use crate::support::{Run, assert_refused, check_runs, totals};

const QUICK: [Run; 6] = [
    Run::Interp,
    Run::AutoCold,
    Run::Jit,
    Run::JitCompact,
    Run::JitSpill,
    Run::AutoWarm,
];

/// The runs that take no storage flag, which `--dfid` refuses
const EXACT: [Run; 4] = [Run::Interp, Run::AutoCold, Run::Jit, Run::AutoWarm];

const PRUNED: &str = "CONSTRAINT Few\nINVARIANT Inv";
const KEPT: &str = "INVARIANT Inv";

/// What the compiled backends do where they are forced
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Compiled {
    Answers,
    /// They stop with this error kind, and the automatic choice interprets
    Stops(&'static str),
}

/// A model that counts `y` up from 0, and sets `x` to `last` on the step to 4
#[derive(Clone, Copy)]
struct Case<'a> {
    what: &'a str,
    last: &'a str,
    defs: &'a str,
    cfg: &'a str,
    args: &'a [&'a str],
    exit: i32,
    /// (generated, distinct, depth)
    counts: (u64, u64, u64),
    /// The states printed
    rows: usize,
    /// Whether the row after them raised
    cut: bool,
    compiled: Compiled,
}

impl<'a> Case<'a> {
    /// The successor to 4 breaks `Inv`, and `Few` pruned it
    fn pruned(what: &'a str, last: &'a str, rows: usize, cut: bool) -> Self {
        Self {
            what,
            last,
            defs: "",
            cfg: PRUNED,
            args: &[],
            exit: 12,
            counts: (5, 4, 4),
            rows,
            cut,
            compiled: Compiled::Answers,
        }
    }

    /// The same with the state kept, which an ALIAS shows
    fn kept(what: &'a str, defs: &'a str, rows: usize, cut: bool) -> Self {
        Self {
            defs,
            cfg: "INVARIANT Inv\nALIAS Al",
            counts: (5, 5, 5),
            ..Self::pruned(what, "0", rows, cut)
        }
    }

    fn with(self, defs: &'a str, cfg: &'a str) -> Self {
        Self { defs, cfg, ..self }
    }

    fn ends(self, exit: i32, counts: (u64, u64, u64)) -> Self {
        Self {
            exit,
            counts,
            ..self
        }
    }

    fn stops(self, kind: &'static str) -> Self {
        Self {
            compiled: Compiled::Stops(kind),
            ..self
        }
    }

    fn dfid(self) -> Self {
        Self {
            args: &["--dfid", "9"],
            ..self
        }
    }

    fn continuing(self) -> Self {
        Self {
            args: &["--continue"],
            ..self
        }
    }

    fn check(&self) {
        self.check_next("Next");
    }

    /// The check with `next` for the next-state action
    fn check_next(&self, next: &str) {
        let Self {
            what,
            last,
            defs,
            cfg,
            ..
        } = self;
        let tla = format!(
            "---- MODULE M ----\n\
             EXTENDS Integers, Sequences, FiniteSets, TLC, TLCExt\n\
             VARIABLES x, y\n\
             Init == x = 0 /\\ y = 0\n\
             Next == y' = y + 1 /\\ x' = IF y = 3 THEN {last} ELSE 0\n\
             Few == y < 4\n\
             Inv == y < 4\n\
             {defs}\n====\n"
        );
        let cfg = format!("INIT Init\nNEXT {next}\nCHECK_DEADLOCK FALSE\n{cfg}");
        let runs: &[Run] = if self.args.is_empty() { &QUICK } else { &EXACT };
        for (run, code, v) in check_runs(runs, &tla, &cfg, &[], self.args) {
            let at = format!("{what} {:?} on {run:?}: {v}", self.args);
            if let Compiled::Stops(kind) = self.compiled
                && !interprets(run)
            {
                assert_refused(&at, code, &v, kind);
                continue;
            }
            assert_eq!(code, Some(self.exit), "{at}");
            assert_eq!(counts(&v), self.counts, "{at}");
            assert_eq!(rows(&v), self.rows, "{at}");
            let cut = if self.cut {
                json!("error")
            } else {
                Value::Null
            };
            assert_eq!(v["trace_unshown"], cut, "{at}");
            if !cfg.contains("ALIAS") {
                for (k, row) in v["trace"].as_array().into_iter().flatten().enumerate() {
                    assert_eq!(row["vars"]["y"], k, "{at}");
                }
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

fn rows(v: &Value) -> usize {
    v["trace"].as_array().map_or(0, Vec::len)
}

#[test]
fn a_pruned_successor_is_printed_where_tlc_can_fingerprint_it() {
    for (last, listed) in [
        ("0", true),
        ("SUBSET (1..2)", true),
        ("<<1, {2}>>", true),
        ("[a |-> SUBSET {1}]", true),
        ("SUBSET (1..32)", false),
        ("Nat", false),
        ("STRING", false),
        ("Seq({1})", false),
        ("<<1, Nat>>", false),
        ("[a |-> Nat]", false),
        ("{Nat}", false),
    ] {
        Case::pruned(last, last, if listed { 5 } else { 4 }, !listed).check();
    }
}

/// An action property and an invariant that raises trace the same successor
#[test]
fn each_failure_of_a_pruned_successor_ends_the_same_way() {
    const PROP: &str = "Prop == [][y' < 4]_y";
    const RAISES: &str = "Bad == IF y = 4 THEN <<1>>[2] = 1 ELSE TRUE";
    for (last, rows) in [("0", 5), ("Nat", 4)] {
        let cut = rows == 4;
        Case::pruned("an action property", last, rows, cut)
            .with(PROP, "CONSTRAINT Few\nPROPERTY Prop")
            .ends(13, (5, 4, 4))
            .check();
        Case::pruned("an invariant that raises", last, rows, cut)
            .with(RAISES, "CONSTRAINT Few\nINVARIANT Bad")
            .ends(75, (5, 4, 4))
            .check();
        Case::pruned("a constraint that raises", last, rows, cut)
            .with(RAISES, "CONSTRAINT Bad")
            .ends(75, (5, 4, 4))
            .check();
    }
}

/// `-continue` ends at an error, whose trace TLC prints more than once. It catches what each one
/// raises, so the exit, counts and rows are those of the search without it
#[test]
fn continuing_ends_at_an_error_whose_trace_is_cut() {
    const RAISES: &str = "Bad == IF y = 4 THEN <<1>>[2] = 1 ELSE TRUE";
    for (last, rows) in [("0", 5), ("Nat", 4)] {
        for (what, cfg) in [
            ("an invariant", "CONSTRAINT Few\nINVARIANT Bad"),
            ("a constraint", "CONSTRAINT Bad"),
        ] {
            Case::pruned(what, last, rows, rows == 4)
                .with(RAISES, cfg)
                .ends(75, (5, 4, 4))
                .continuing()
                .check();
        }
    }
}

/// The printed rows are those before the pruned successor even where that leaves the initial
/// state alone
#[test]
fn an_initial_parent_is_printed_alone() {
    for (last, rows) in [("0", 2), ("Nat", 1)] {
        let defs = format!(
            "First == y' = y + 1 /\\ x' = {last}\n\
             Zero == y < 1"
        );
        Case::pruned("from the initial state", last, rows, rows == 1)
            .with(&defs, "CONSTRAINT Zero\nINVARIANT Zero")
            .ends(12, (2, 1, 1))
            .check_next("First");
    }
}

/// A set of unlike members fails as TLC sorts it. Generated code keeps no such set
#[test]
fn a_set_tlc_cannot_sort_ends_the_rows_too() {
    let unlike = |what, last| Case::pruned(what, last, 4, true).stops("runner");
    unlike("an invariant", "{1, TRUE}").check();
    unlike("in a tuple", "<<{1, TRUE}>>").check();
    unlike("an action property", "{1, TRUE}")
        .with("Prop == [][y' < 4]_y", "CONSTRAINT Few\nPROPERTY Prop")
        .ends(13, (5, 4, 4))
        .check();
    unlike("an invariant that raises", "{1, TRUE}")
        .with(
            "Bad == IF y = 4 THEN <<1>>[2] = 1 ELSE TRUE",
            "CONSTRAINT Few\nINVARIANT Bad",
        )
        .ends(75, (5, 4, 4))
        .check();
}

/// TLC fingerprints the ALIAS's record in place of the state, for every row but that of an
/// initial state it recovered by fingerprint, whose record keeps the state's
#[test]
fn an_alias_ends_the_rows_where_its_record_does() {
    for (what, body, rows, cut) in [
        ("a record TLC lists", "[x |-> x, y |-> y]", 5, false),
        ("other fields", "[z |-> Nat]", 5, false),
        (
            "from the third state on",
            "[x |-> IF y = 2 THEN Nat ELSE 0, y |-> y]",
            2,
            true,
        ),
        ("in every state", "[x |-> x, y |-> Nat]", 1, true),
        (
            "text TLC cannot write",
            "[x |-> x, y |-> {y, TRUE}]",
            0,
            true,
        ),
        (
            "text TLC cannot write from the third state on",
            "[x |-> x, y |-> IF y = 2 THEN {y, TRUE} ELSE {}]",
            2,
            true,
        ),
    ] {
        let defs = format!("Al == {body}");
        Case::kept(what, &defs, rows, cut).check();
    }
    // the record of the pruned state hides the set the state holds, or not
    for (what, body, rows) in [
        ("hidden", "[x |-> 1, y |-> y]", 5),
        ("shown", "[x |-> x, y |-> y]", 4),
    ] {
        let defs = format!("Al == {body}");
        Case::pruned(what, "Nat", rows, rows == 4)
            .with(&defs, "CONSTRAINT Few\nINVARIANT Inv\nALIAS Al")
            .check();
    }
}

/// An initial parent is held, so TLC fingerprints its ALIAS record
#[test]
fn an_alias_of_a_held_initial_state_is_fingerprinted() {
    let defs = "Al == [x |-> x, y |-> Nat]\nZero == y < 1";
    Case::kept("the first step", defs, 0, true)
        .with(defs, "INVARIANT Zero\nALIAS Al")
        .ends(12, (2, 2, 2))
        .check();
    let defs = "Al == [x |-> x, y |-> y]\nZero == y < 1";
    Case::kept("the first step", defs, 2, false)
        .with(defs, "INVARIANT Zero\nALIAS Al")
        .ends(12, (2, 2, 2))
        .check();
}

/// The iterative deepening search prints the states it holds, and fingerprints a successor only
/// after it has every successor of the action, so an unlisted set ends a kept successor's check
/// with exit 255 and the whole path to it
#[test]
fn depth_first_traces_end_as_tlcs() {
    for (last, rows) in [("0", 5), ("SUBSET (1..32)", 4), ("Nat", 4), ("STRING", 4)] {
        Case::pruned(last, last, rows, rows == 4)
            .ends(12, (11, 4, 4))
            .dfid()
            .check();
    }
    // the row of an action property's successor is never fingerprinted
    for last in ["0", "Nat"] {
        Case::pruned(last, last, 5, false)
            .with("Prop == [][y' < 4]_y", "CONSTRAINT Few\nPROPERTY Prop")
            .ends(13, (11, 4, 4))
            .dfid()
            .check();
    }
    Case::pruned("kept", "0", 5, false)
        .with("", KEPT)
        .ends(12, (11, 5, 5))
        .dfid()
        .check();
    for last in ["SUBSET (1..32)", "Nat", "STRING", "<<1, Nat>>"] {
        Case::pruned(last, last, 5, false)
            .with("", KEPT)
            .ends(255, (12, 4, 4))
            .dfid()
            .check();
    }
    // the text of an unsortable set raises first
    Case::pruned("kept and unsortable", "{1, TRUE}", 4, true)
        .with("", KEPT)
        .ends(255, (12, 4, 4))
        .dfid()
        .stops("runner")
        .check();
}

/// TLC generates every successor of the action before it fingerprints the first, and again as it
/// reports the error, and counts each
#[test]
fn a_depth_first_count_holds_the_actions_other_successors() {
    for (what, next, rows, want) in [
        (
            "the same one twice",
            "\\E k \\in 1..2 : y' = y + 1 /\\ x' = IF y = 3 THEN Nat ELSE 0",
            5,
            (21, 4, 4),
        ),
        (
            "kept ones before and after",
            "\\E k \\in 0..3 : y < 9 /\\ y' = y + 1 /\\ x' = IF y = 3 /\\ k = 2 THEN Nat \
             ELSE IF y = 3 THEN k ELSE 0",
            5,
            (43, 6, 5),
        ),
        (
            "one that raises after it",
            "\\E k \\in 1..3 : y < 9 /\\ y' = y + 1 /\\ x' = IF y = 3 THEN \
             IF k = 3 THEN 1 \\div 0 ELSE Nat ELSE 0",
            5,
            (30, 4, 4),
        ),
    ] {
        let defs = format!("Step == {next}");
        Case::pruned(what, "0", rows, false)
            .with(&defs, "")
            .ends(255, want)
            .dfid()
            .check_next("Step");
    }
}

/// What the check cannot answer is refused by name, and its neighbor is answered
#[test]
fn what_cannot_follow_a_cut_trace_is_refused() {
    const AL: &str = "Al == [x |-> x, y |-> {y, TRUE}]";
    for (what, last, defs, cfg, args, exit) in [
        ("going on", "Nat", "", PRUNED, &["--continue"][..], None),
        ("going on", "0", "", PRUNED, &["--continue"][..], Some(12)),
        // no action gives the last state again, and TLC prints it by itself and exits 1
        (
            "a set of no known size",
            r"(Int \cap Nat) \cap ({1} \X {1})",
            "",
            PRUNED,
            &[],
            None,
        ),
        (
            "an initial state's record",
            "0",
            &format!("{AL}\nNever == y > 0"),
            "INVARIANT Never\nALIAS Al",
            &[],
            None,
        ),
        (
            "an initial state's record",
            "0",
            "Al == [x |-> x, y |-> {y, 1}]\nNever == y > 0",
            "INVARIANT Never\nALIAS Al",
            &[],
            Some(12),
        ),
    ] {
        let tla = format!(
            "---- MODULE M ----\n\
             EXTENDS Integers, TLC\n\
             VARIABLES x, y\n\
             Init == x = 0 /\\ y = 0\n\
             Next == y' = y + 1 /\\ x' = IF y = 3 THEN {last} ELSE 0\n\
             Few == y < 4\n\
             Inv == y < 4\n\
             {defs}\n====\n"
        );
        let cfg = format!("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n{cfg}");
        for (run, code, v) in check_runs(&[Run::Interp, Run::AutoCold], &tla, &cfg, &[], args) {
            let at = format!("{what} with {last} on {run:?}: {v}");
            match exit {
                Some(_) => assert_eq!(code, exit, "{at}"),
                None => assert_refused(&at, code, &v, "runner"),
            }
        }
    }
}
