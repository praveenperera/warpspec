//! Exit codes and counts of an error raised while comparing a lazy set that holds a failing
//! filter, taken from TLC (`tools/tla2tools.jar`) for every model here
//!
//! TLC runs `a.equals(b)` inside a handler of `a`, which turns an error of either operand into
//! a `FingerprintException` (exit 75) where `a` has a source. Without one, the error of `\div`
//! keeps its own exit, 255

#[path = "support/harness.rs"]
mod harness;

use harness::{AUTO_COLD, counts, json, run};

const BACKENDS: [&str; 2] = ["interp", AUTO_COLD];

/// Wrapped by a receiver that has a source
const WRAPPED: i32 = 75;
/// Left as the standard module raised it
const MODULE: i32 = 255;
/// An invariant that raised on a state after the first
const LATER_INVARIANT: i32 = 76;

/// Filters TLC keeps lazy, since it cannot reduce their base: each holds `{}`, then fails
const LAZY_FILTERS: [&str; 3] = ["Subsets", "Intervals", "Listeds"];
/// Filters TLC lists as it evaluates them, before a composite set around them exists
const EAGER_FILTERS: [&str; 2] = ["Interval", "Listed"];

const DEFINITIONS: &str = r"EXTENDS Integers, FiniteSets, Sequences, TLC
CONSTANT C
VARIABLES x, y
Subsets == {s \in SUBSET {x} : IF s = {} THEN TRUE ELSE 1 \div 0 = 0}
Intervals == {s \in SUBSET (1..2) : IF s = {} THEN TRUE ELSE x \div 0 = 0}
Listeds == {s \in SUBSET {0, 1} : IF s = {} THEN TRUE ELSE x \div 0 = 0}
Interval == {i \in 1..2 : IF i = 1 THEN TRUE ELSE x \div 0 = 0}
Listed == {i \in {0, 1} : IF i = 0 THEN TRUE ELSE x \div 0 = 0}
Printing == {s \in SUBSET {x} : PrintT(s) /\ IF s = {} THEN TRUE ELSE 1 \div 0 = 0}
Passing == {s \in SUBSET {x} : s = {}}
Empty == {}";

/// Where a model evaluates its expression
#[derive(Clone, Copy, Debug)]
enum At {
    /// The guard of the step out of `x = 6`
    Step,
    Init,
    /// An invariant, on the initial state
    FirstInvariant,
    /// An invariant, on `x = 6`
    LaterInvariant,
    /// `y'`, in the step out of `x = 6`
    NextValue,
}

impl At {
    fn module(self, expr: &str) -> String {
        let (init, next, inv) = match self {
            At::Step => (
                "TRUE",
                format!("(x = 6 => {expr}) /\\ y' = y"),
                "TRUE".into(),
            ),
            At::Init => (expr, "y' = y".into(), "TRUE".into()),
            At::FirstInvariant => ("TRUE", "y' = y".into(), expr.to_owned()),
            At::LaterInvariant => ("TRUE", "y' = y".into(), format!("x = 6 => {expr}")),
            At::NextValue => (
                "TRUE",
                format!("y' = (IF x = 6 THEN {expr} ELSE {{}})"),
                "TRUE".into(),
            ),
        };
        format!(
            "---- MODULE M ----\n{DEFINITIONS}\n\
             Init == x = 0 /\\ y = {{}} /\\ {init}\n\
             Next == x < 8 /\\ {next} /\\ x' = x + 1\n\
             Inv == {inv}\n====\n"
        )
    }

    /// TLC's distinct and generated states and depth when the expression fails
    fn counts(self) -> (u64, u64, u64) {
        match self {
            At::Step | At::LaterInvariant => (7, 7, 7),
            At::Init => (0, 0, 0),
            At::FirstInvariant => (1, 1, 1),
            At::NextValue => (7, 8, 7),
        }
    }
}

fn check(at: At, expr: &str, exit: i32) {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("M.tla");
    std::fs::write(&spec, at.module(expr)).unwrap();
    std::fs::write(
        spec.with_extension("cfg"),
        "CONSTANT C = {}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    )
    .unwrap();
    for backend in BACKENDS {
        let output = run(&[
            "check",
            spec.to_str().unwrap(),
            "--cpu",
            "--threads",
            "1",
            "--json",
            "--cpu-backend",
            backend,
        ]);
        let report = json(&output);
        let what = format!("{backend}, {at:?}: {expr}\n{report}");
        assert_eq!(output.status.code(), Some(exit), "{what}");
        assert_eq!(
            report["error"]["message"], "The second argument of \\div is 0.",
            "{what}"
        );
        assert_eq!(counts(&report), at.counts(), "{what}");
    }
}

/// Each composite of `filter`, with a nonempty set of its first member
fn composites(filter: &str) -> [(String, &'static str); 4] {
    [
        (format!(r"({{0}} \X {filter})"), "{<<0, {}>>}"),
        (format!("[a : {filter}]"), "{[a |-> {}]}"),
        (format!("[{{0}} -> {filter}]"), r"{[z \in {0} |-> {}]}"),
        (format!("(SUBSET {filter})"), "{{}}"),
    ]
}

#[test]
fn a_composite_left_operand_wraps_its_filters_error() {
    for filter in LAZY_FILTERS {
        for (set, nonempty) in composites(filter) {
            for expr in [
                format!("({set} # {{}}) \\/ TRUE"),
                format!("({set} = {{}}) \\/ TRUE"),
                format!("({set} = {nonempty}) \\/ TRUE"),
            ] {
                check(At::Step, &expr, WRAPPED);
            }
        }
    }
}

/// TLC evaluates a filter of an interval or of a listed set where it stands, so its error never
/// enters the composite set's operation
#[test]
fn an_eagerly_listed_filter_keeps_its_own_exit() {
    for filter in EAGER_FILTERS {
        for (set, nonempty) in composites(filter) {
            for expr in [
                format!("({set} # {{}}) \\/ TRUE"),
                format!("({{}} = {set}) \\/ TRUE"),
                format!("({set} = {nonempty}) \\/ TRUE"),
            ] {
                check(At::Step, &expr, MODULE);
            }
        }
    }
}

#[test]
fn the_left_operand_alone_decides_the_exit() {
    for (expr, exit) in [
        // the left set has a source, so it wraps the right one's error too
        (r"({0} \X Subsets) # Passing", WRAPPED),
        (r"({0} \X {1}) # Subsets", WRAPPED),
        (r"({0} \X Passing) # ({0} \X Subsets)", WRAPPED),
        (r"({0} \X Subsets) # ({0} \X Passing)", WRAPPED),
        (r"({0} \X Subsets) # y", WRAPPED),
        (r"({0} \X Subsets) # C", WRAPPED),
        (r"(SUBSET Subsets) # (SUBSET {{}})", WRAPPED),
        (r"[Subsets -> {0}] # [Passing -> {0}]", WRAPPED),
        (r"[a : Passing] # [a : Subsets]", WRAPPED),
        (r"(Subsets \cup {{5}}) # {}", WRAPPED),
        (r"(UNION {Subsets}) # {}", WRAPPED),
        // TLC copies a filter without its source
        ("Subsets # {}", MODULE),
        ("Interval # {}", MODULE),
        ("Passing # Subsets", MODULE),
        (r"Passing # ({0} \X Subsets)", MODULE),
        (r"Passing # (Subsets \cup {{5}})", MODULE),
        ("Passing # (UNION {Subsets})", MODULE),
        // a module's value, a state's and a constant's have none
        (r"(1..3) # ({0} \X Subsets)", MODULE),
        ("Seq(Subsets) # Seq({{}})", MODULE),
        (r"BOOLEAN # ({0} \X Subsets)", MODULE),
        (r"y # ({0} \X Subsets)", MODULE),
        (r"y # (Subsets \cup {{5}})", MODULE),
        (r"C # ({0} \X Subsets)", MODULE),
        (r"Empty # ({0} \X Subsets)", MODULE),
    ] {
        check(At::Step, expr, exit);
    }
}

#[test]
fn a_composite_sets_other_operations_wrap_its_filters_error() {
    for expr in [
        r"Cardinality({0} \X Subsets) = 1",
        r"({0} \X Subsets) \in {{}}",
        r#"ToString({0} \X Subsets) # """#,
    ] {
        check(At::Step, expr, WRAPPED);
    }
    for expr in [
        r#"ToString(Subsets) # """#,
        r"Permutations({0} \X Subsets) # {}",
        r"Permutations(Subsets \cup {{5}}) # {}",
    ] {
        check(At::Step, expr, MODULE);
    }
    check(At::NextValue, r"{0} \X Subsets", WRAPPED);
    check(At::NextValue, r"<<{0} \X Subsets>>", WRAPPED);
    check(At::NextValue, "Subsets", MODULE);
}

#[test]
fn an_initial_state_or_invariant_has_its_own_exit() {
    for expr in [
        r"({0} \X Lazy) # {}",
        "Lazy # {}",
        r"Passing # ({0} \X Lazy)",
    ] {
        let expr = expr.replace("Lazy", "Subsets");
        check(At::Init, &expr, WRAPPED);
        check(At::FirstInvariant, &expr, WRAPPED);
        check(At::LaterInvariant, &expr, LATER_INVARIANT);
    }
}

#[test]
fn a_set_literal_on_the_left_wraps_the_right_operands_error() {
    for filter in LAZY_FILTERS {
        for (set, nonempty) in composites(filter) {
            for expr in [
                format!("({{}} # {set}) \\/ TRUE"),
                format!("({{}} = {set}) \\/ TRUE"),
                format!("({nonempty} = {set}) \\/ TRUE"),
            ] {
                check(At::Step, &expr, WRAPPED);
            }
        }
    }
    check(At::Step, "{} # Subsets", WRAPPED);
    check(At::Step, r"{} # (Subsets \cup {{5}})", WRAPPED);
}

/// The source belongs to the value, whichever names and conditionals pass it on
#[test]
fn a_left_operand_keeps_its_source_through_names_and_conditionals() {
    for left in [
        "(IF x = 6 THEN {} ELSE {1})",
        "(CASE x = 6 -> {} [] OTHER -> {1})",
    ] {
        check(At::Step, &format!(r"{left} # ({{0}} \X Subsets)"), WRAPPED);
    }
    for expr in [
        r"LET a == {} b == {0} \X Subsets IN a # b",
        r"<<{}>> # <<{0} \X Subsets>>",
        r"[a |-> {}] # [a |-> {0} \X Subsets]",
        r"\A a \in {1} : ({a} # ({0} \X Subsets)) \/ TRUE",
    ] {
        check(At::Step, expr, WRAPPED);
    }
}

/// The interpreter lists a set itself where a predicate prints, still inside the comparison
#[test]
fn a_filter_that_prints_raises_through_the_left_operand() {
    for (expr, exit) in [
        (r"({0} \X Printing) # {}", WRAPPED),
        ("[a : Printing] = {}", WRAPPED),
        (r"[{0} -> Printing] # {}", WRAPPED),
        (r"{} # ({0} \X Printing)", WRAPPED),
        ("{} = [a : Printing]", WRAPPED),
        (r"y # ({0} \X Printing)", MODULE),
        (r"C # [{0} -> Printing]", MODULE),
        ("Empty # [a : Printing]", MODULE),
    ] {
        check(At::Step, expr, exit);
    }
}
