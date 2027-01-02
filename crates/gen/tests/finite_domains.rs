//! One-worker TLC counts for closed scalar domains, whole histories and symmetry

#[path = "../../../tests/support/reference.rs"]
mod reference;

#[path = "support/parity.rs"]
mod parity;

use std::fs;
use std::path::PathBuf;
use std::process::Command;

use parity::{Case, Decline, End, invariant_error, on_checker_stack, violated};
use serde_json::{Value, json};
use warpspec_gen::pipeline::{Sort, VarRepr};

#[test]
fn mixed_keys_keep_their_kind_and_skip_absent_updates() {
    on_checker_stack(|| {
        let model = Case::new(
            "Symbols",
            r#"EXTENDS Naturals
CONSTANT a, b
VARIABLES pc, key, color, seen
Domain == {a,"a"}
Init == /\ pc = [i \in Domain |-> "run"]
        /\ key = a /\ color = a /\ seen = {}
Next == /\ pc' = [pc EXCEPT ![key] = "done", ![b] = 1 \div 0]
        /\ key' = IF key = a THEN "a" ELSE a
        /\ color' = IF color = a THEN "a" ELSE a
        /\ seen' = seen \cup {[color |-> color]}
Inv == /\ pc[key] \in {"run", "done"}
       /\ key = color /\ color \in Domain
       /\ (color = "a") = (color /= a)
       /\ (key \in {a}) = (key = a)
       /\ (key \in {"a"}) = (key = "a")
       /\ seen \subseteq [color : Domain]
       /\ (CHOOSE x \in Domain : TRUE) = a"#,
            "CONSTANT a = a
CONSTANT b = b
INIT Init
NEXT Next
INVARIANT Inv",
        )
        .compiles(End::Pass, (4, 5, 4));
        let vars = &model.package.plan().schema.vars;
        assert!(matches!(&vars[0].sort, Sort::Function { dom, .. } if **dom == Sort::Symbol));
        assert!(matches!(&vars[3].repr, VarRepr::BitSet { universe, .. } if universe.len()==2));
        Case::new(
            "Absent",
            r#"CONSTANT a, b
VARIABLES pc, key
Init == pc = [i \in {a, "a"} |-> "run"] /\ key = a
Next == /\ key' = b /\ pc' = [pc EXCEPT ![a] = pc[key]]"#,
            "CONSTANT a = a
CONSTANT b = b
INIT Init
NEXT Next",
        )
        .compiles(End::NextError, (2, 2, 2));
    });
}

#[test]
fn mixed_values_follow_choice_and_reject_numeric_order() {
    on_checker_stack(|| {
        Case::new(
            "Choice",
            r#"CONSTANT a
VARIABLE x
Init == x = a
Next == x' = IF x = a THEN "a" ELSE a
Inv == (CHOOSE y \in {x, a} : TRUE) = a"#,
            "CONSTANT a = a
INIT Init
NEXT Next
INVARIANT Inv",
        )
        .compiles(End::Pass, (2, 3, 2));
        Case::new(
            "Order",
            r#"EXTENDS Naturals
CONSTANT a
VARIABLE x
Init == x = a
Next == x' = IF x = a THEN "a" ELSE a
Inv == x < 3"#,
            "CONSTANT a = a
INIT Init
NEXT Next
INVARIANT Inv",
        )
        .compiles(invariant_error("Inv"), (1, 1, 1));
        Case::new(
            "Sorted",
            r#"EXTENDS Naturals, TLC
CONSTANT a
VARIABLE x
Init == x = a
Next == x' = IF x = a THEN "a" ELSE a
Less(l,r) == l < r
Inv == SortSeq(<<x, a>>, Less)[1] = a"#,
            "CONSTANT a = a
INIT Init
NEXT Next
INVARIANT Inv",
        )
        .declines(invariant_error("Inv"), (1, 1, 1), Decline::Feature);
    });
}

#[test]
fn whole_histories_test_members_in_order() {
    on_checker_stack(|| {
        Case::new(
            "History",
            r#"EXTENDS Naturals, Sequences
CONSTANT None, Readers
VARIABLES h, slot
Init == h = [r \in Readers |-> <<>>] /\ slot = None
Next == \E r \in Readers :
    /\ Len(h[r]) < 3
    /\ h' = [h EXCEPT ![r] = Append(@, slot)]
    /\ slot' = IF slot = None THEN 0 ELSE None
Inv == /\ slot \in Nat \cup {None}
       /\ \A r \in Readers : (h[r] \in Seq(Nat)) = (\A i \in 1..Len(h[r]) : h[r][i] /= None)"#,
            "CONSTANT None = None
CONSTANT Readers = {a, b}
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
INVARIANT Inv",
        )
        .compiles(End::Pass, (58, 63, 7));
        Case::new(
            "BadHistory",
            r#"EXTENDS Naturals, Sequences
CONSTANT R
VARIABLE h
Init == h = [r \in R |-> <<>>]
Next == \E r \in R :
    /\ Len(h[r]) < 2
    /\ h' = [h EXCEPT ![r] = Append(@, IF Len(@) = 0 THEN 1 ELSE "bad")]
Inv == \A r \in R : h[r] \in Seq(Nat)"#,
            "CONSTANT R = {a}
INIT Init
NEXT Next
INVARIANT Inv",
        )
        .compiles(invariant_error("Inv"), (3, 3, 3));
    });
}

#[test]
fn symmetry_renames_live_entries_and_keeps_padding_zero() {
    on_checker_stack(|| {
        Case::new(
            "Orbit",
            r#"EXTENDS Naturals, Sequences, TLC
CONSTANT N, Empty
VARIABLES log, lease
Sym == Permutations(N)
Init == log = [n \in N |-> <<>>] /\ lease = Empty
Next == \E n, m \in N :
    /\ Len(log[n]) < 2
    /\ log' = [log EXCEPT ![n] = Append(@, m)]
    /\ lease' = [owner |-> n, count |-> Len(log[n]) + 1]
Inv == lease = Empty \/ Len(log[lease.owner]) = lease.count"#,
            "CONSTANT N = {a,b,c}
CONSTANT Empty = Empty
INIT Init
NEXT Next
INVARIANT Inv
SYMMETRY Sym
CHECK_DEADLOCK FALSE",
        )
        .compiles(End::Pass, (1028, 2686, 7));
    });
}

#[test]
fn fairness_sees_both_symbol_kinds() {
    on_checker_stack(|| {
        Case::new(
            "Fair",
            r#"CONSTANT a
VARIABLE x
Init == x = a
Next == x' = IF x = a THEN "a" ELSE a
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Live == []<>(x = "a")"#,
            "CONSTANT a = a
SPECIFICATION Spec
PROPERTY Live",
        )
        .compiles(End::Pass, (2, 3, 2));
    });
}

const CONFIG: &str = "CONSTANT a = a\nINIT Init\nNEXT Next\nINVARIANT Inv";
const SYMBOL_STEP: &str = r#"IF x = a THEN "a" ELSE a"#;
const INTEGER_STEP: &str = "IF x = a THEN 0 ELSE IF x = 0 THEN 1 ELSE a";
const RECORD: &str = "[a |-> 0, b |-> 0]";
const UPDATE: &str = "[x EXCEPT ![a] = 1]";

fn body(init: &str, next: &str, flag: &str, invariant: &str) -> String {
    format!(
        r"EXTENDS Naturals, Sequences
CONSTANT a
VARIABLES x, y
Init == x = {init} /\ y = FALSE
Next == x' = ({next}) /\ y' = ({flag})
Inv == {invariant}"
    )
}

fn transition(name: &str, init: &str, next: &str, flag: &str, invariant: &str) -> Case {
    Case::new(name, &body(init, next, flag, invariant), CONFIG)
}

#[test]
fn equality_preserves_the_kinds_inside_tuples_and_records() {
    on_checker_stack(|| {
        let step = INTEGER_STEP;
        for (name, next, inv) in [
            ("Pair", step, "<<x>> = <<a>>"),
            ("PairTwo", step, "<<x,x>> = <<a,a>>"),
            ("Nest", step, "[k |-> <<x>>] = [k |-> <<a>>]"),
            ("Added", step, "<<x>> = Append(<<>>,a)"),
            (
                "RecordEq",
                "IF x = a THEN [k |-> 1] ELSE a",
                "<<x>> = <<a>>",
            ),
        ] {
            transition(name, "a", next, "y", inv).compiles(violated("Inv"), (2, 2, 2));
        }
    });
}

#[test]
fn symbol_operations_use_the_kind_in_the_current_state() {
    on_checker_stack(|| {
        for (name, inv) in [("DomOp", r#"DOMAIN x = {"k"}"#), ("BadLen", "Len(x) = 1")] {
            transition(name, "a", SYMBOL_STEP, "y", inv)
                .compiles(invariant_error("Inv"), (1, 1, 1));
        }
        for (name, inv) in [
            ("FieldOp", "x.k = 1"),
            ("ApplyOp", r#"x[1] = "a""#),
            ("HeadOp", r#"Head(x) = "a""#),
            ("AppendOp", r#"Append(x,"b") = "ab""#),
            ("SelectOp", r#"SelectSeq(x,LAMBDA v : TRUE) = "a""#),
        ] {
            transition(name, "a", SYMBOL_STEP, "y", &format!(r"x = a \/ {inv}"))
                .compiles(invariant_error("Inv"), (2, 2, 2));
        }
        for (name, inv) in [
            ("GoodLen", "Len(x) = 1"),
            ("TailOp", r#"Tail(x) = """#),
            ("ConcatOp", r#"x \o "b" = "ab""#),
            ("SubOp", r#"SubSeq(x,1,1) = "a""#),
        ] {
            transition(name, "a", SYMBOL_STEP, "y", &format!(r"x = a \/ {inv}"))
                .compiles(End::Pass, (2, 3, 2));
        }
    });
}

#[test]
fn record_updates_require_strings_even_when_the_key_is_absent() {
    on_checker_stack(|| {
        let record = RECORD;
        let update = UPDATE;
        transition("RecKey", record, update, "y", "TRUE").compiles(End::NextError, (1, 1, 1));
        transition(
            "RecMixed",
            record,
            r#"[x EXCEPT ![IF y THEN a ELSE "a"] = 1]"#,
            "~y",
            "TRUE",
        )
        .compiles(End::NextError, (2, 2, 2));
        transition("FunKey", r#"[i \in {"a","b"} |-> 0]"#, update, "y", "TRUE")
            .compiles(End::Pass, (1, 2, 1));
        transition(
            "RecStr",
            record,
            r#"[x EXCEPT !["missing"] = 1 \div 0]"#,
            "y",
            "TRUE",
        )
        .compiles(End::Pass, (1, 2, 1));
    });
}

#[test]
fn a_string_of_any_length_is_not_a_cartesian_tuple() {
    on_checker_stack(|| {
        for text in [r#""""#, r#""a""#, r#""aa""#] {
            let member = |v: &str| format!(r"{v} \in {{1}} \X {{2}}");
            let next = format!("IF x = a THEN {text} ELSE a");
            transition("StaticProd", "a", &next, &member(text), "TRUE")
                .compiles(End::NextError, (1, 1, 1));
            transition(
                "StringProd",
                text,
                &format!(r#"IF x = "z" THEN {text} ELSE "z""#),
                &member("x"),
                "TRUE",
            )
            .compiles(End::NextError, (1, 1, 1));
            transition("SymbolProd", "a", &next, &member("x"), "TRUE")
                .compiles(End::NextError, (2, 2, 2));
            let varying = format!("IF x = a THEN {text} ELSE <<1,2>>");
            transition("VaryProd", "a", &varying, &member("x"), "TRUE")
                .compiles(End::NextError, (2, 2, 2));
        }
    });
}

fn cli() -> PathBuf {
    let build = Command::new(env!("CARGO"))
        .args([
            "build",
            "--locked",
            "--bin",
            "warpspec",
            "--message-format=json",
        ])
        .current_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
        .output()
        .unwrap();
    assert!(
        build.status.success(),
        "{}",
        String::from_utf8_lossy(&build.stderr)
    );
    String::from_utf8(build.stdout)
        .unwrap()
        .lines()
        .filter_map(|line| serde_json::from_str::<Value>(line).ok())
        .find_map(|msg| msg["executable"].as_str().map(PathBuf::from))
        .expect("the compiled warpspec CLI")
}

#[test]
fn cpu_modes_keep_the_exit_code_and_the_exact_trace() {
    let binary = cli();
    let cases = [
        (
            body("a", INTEGER_STEP, "y", "<<x>> = <<a>>"),
            12,
            vec!["a", "0"],
        ),
        (
            body("a", SYMBOL_STEP, "y", r"x = a \/ x.k = 1"),
            76,
            vec!["a", r#""a""#],
        ),
        (body(RECORD, UPDATE, "y", "TRUE"), 75, vec![RECORD]),
        (
            body("a", SYMBOL_STEP, r"x \in {1} \X {2}", "TRUE"),
            75,
            vec!["a", r#""a""#],
        ),
    ];
    for (source, exit, states) in cases {
        let dir = tempfile::tempdir().unwrap();
        fs::write(
            dir.path().join("Step.tla"),
            format!("---- MODULE Step ----\n{source}\n====\n"),
        )
        .unwrap();
        fs::write(dir.path().join("Step.cfg"), CONFIG).unwrap();
        fs::create_dir(dir.path().join("spill")).unwrap();
        for (backend, storage) in [
            ("auto", &[][..]),
            ("jit", &[]),
            ("rustc", &[]),
            ("jit", &["--compact", "1024"]),
            ("jit", &["--spill", "spill", "--spill-ram", "256M"]),
        ] {
            let output = Command::new(reference::checker(backend, &binary))
                .current_dir(dir.path())
                .args([
                    "check",
                    "Step.tla",
                    "--cpu",
                    "--threads",
                    "1",
                    "--cpu-backend",
                    backend,
                    "--json",
                ])
                .args(storage)
                .env("WARPSPEC_NO_GPU", "1")
                .output()
                .unwrap();
            let report: Value = serde_json::from_slice(&output.stdout).expect("CLI report");
            assert_eq!(
                output.status.code(),
                Some(exit),
                "{backend} {storage:?} {report}"
            );
            assert_eq!(report["exit_code"], exit);
            let trace = report["trace"].as_array().expect("counterexample");
            assert_eq!(trace.len(), states.len());
            for (i, (state, x)) in trace.iter().zip(&states).enumerate() {
                assert_eq!(state["state"], i + 1);
                assert_eq!(
                    state["action"],
                    if i == 0 { "Initial predicate" } else { "Next" }
                );
                // the TLA rendering distinguishes the model value from the string
                assert_eq!(state["tla"], json!({"x": x, "y": "FALSE"}));
            }
        }
    }
}

#[test]
fn missing_outer_field_skips_the_inner_record_key() {
    on_checker_stack(|| {
        transition(
            "NestedAbsent",
            &format!("[f |-> {RECORD}]"),
            r#"[x EXCEPT ![IF y THEN "f" ELSE "zz"][a] = 1]"#,
            "~y",
            "TRUE",
        )
        .compiles(End::NextError, (2, 2, 2));
    });
}

#[test]
fn matching_domains_do_not_make_a_record_a_listed_function() {
    on_checker_stack(|| {
        transition(
            "NestedFunction",
            &format!(r#"[f |-> {RECORD}, g |-> [i \in {{"a","b"}} |-> 0]]"#),
            r#"[x EXCEPT ![IF y THEN "f" ELSE "g"][a] = 1]"#,
            "~y",
            "TRUE",
        )
        .declines(End::NextError, (2, 2, 2), Decline::Identity);
    });
}

#[test]
fn alternating_model_and_record_rejects_a_non_string_key() {
    on_checker_stack(|| {
        transition(
            "Alternating",
            "a",
            &format!("IF x = a THEN {RECORD} ELSE IF y THEN {UPDATE} ELSE a"),
            "~y",
            "TRUE",
        )
        .compiles(End::NextError, (2, 2, 2));
    });
}
