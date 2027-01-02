//! Configured domains and per-key histories through startup, layout and JIT search

#[path = "support/parity.rs"]
mod parity;

use parity::{Answer, CPU, Case, Decline, End, on_checker_stack};
use warpspec_gen::pipeline::passes::analyze;
use warpspec_gen::pipeline::schema::infer_schema;
use warpspec_gen::pipeline::{
    CompileOptions, CompileRequest, CompileTarget, DeclineReason, TrapReason, VarRepr, compile,
};
use warpspec_lir::GpuModule;

const CLIENT: &str = r#"EXTENDS Naturals
CONSTANT q
VARIABLE pc
Ids == 1..3
Init == pc = [i \in q \cup {"client"} |-> "run"]
Next == /\ pc["client"] = "run"
        /\ pc' = [pc EXCEPT !["client"] = "done"]"#;

#[test]
fn configured_processes_keep_a_listed_domain() {
    on_checker_stack(|| {
        Case::new(
            "Client",
            CLIENT,
            "CONSTANT q = {q}\nINIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE",
        )
        .compiles(End::Pass, (2, 2, 2));
    });
}

/// TLC fails to sort the domain `q \cup {"client"}` before the first state, which the compiler
/// finds out too: Init has no state to compile
#[test]
fn interval_replacements_and_typed_model_mismatches_fail_in_init() {
    on_checker_stack(|| {
        for binding in ["q <- Ids", "q = {Q_a}"] {
            let cfg = format!("CONSTANT {binding}\nINIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE");
            Case::new("Client", CLIENT, &cfg).declines(
                End::InitError,
                (0, 0, 0),
                Decline::InitialEvaluation,
            );
        }
    });
}

fn histories() -> Case {
    Case::new(
        "Histories",
        r#"EXTENDS Naturals, Sequences
CONSTANT Readers
VARIABLE history
Init == history = [r \in Readers |-> <<>>]
Next == \E r \in Readers :
          /\ Len(history[r]) < 10
          /\ history' = [history EXCEPT ![r] = Append(@, IF Len(@) = 0 THEN "start" ELSE Len(@))]"#,
        "CONSTANT Readers = {r1, r2}\nINIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE",
    )
}

#[test]
fn open_histories_share_one_handle_per_reader() {
    on_checker_stack(|| {
        let model = histories().compiles(End::Pass, (121, 221, 21));
        let schema = &model.package.plan().schema;
        assert_eq!(schema.state_words, 1);
        assert!(
            matches!(&schema.vars[0].repr, VarRepr::Function { range, .. } if **range == VarRepr::Interned)
        );
    });
}

const APPEND: &str = r#"EXTENDS Naturals, Sequences
CONSTANT Readers
VARIABLE h
Init == h = [r \in Readers |-> <<>>]
Next == \E r \in Readers :
          \/ /\ Len(h[r]) < 4
             /\ h' = [h EXCEPT ![r] = Append(@, IF Len(@) = 0 THEN "start" ELSE Len(@))]"#;
const READERS: &str = "CONSTANT Readers = {r1, r2}\nINIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE";

#[test]
fn interned_histories_update_each_integer_index() {
    on_checker_stack(|| {
        let body = format!(
            r#"{APPEND}
          \/ \E i \in 2..Len(h[r]) :
                /\ h[r][i] < 6
                /\ h' = [h EXCEPT ![r][i] = @ + 1]"#
        );
        Case::new("Update", &body, READERS)
            .gives(Answer::Searched(End::Pass, (24_964, 119_449, 33)));
    });
}

#[test]
fn interned_histories_keep_their_domain_through_nested_updates() {
    on_checker_stack(|| {
        for (name, update, counts) in [
            ("First", "![r][1] = 0", (81, 271, 11)),
            ("Nested", "![r] = [@ EXCEPT ![1] = 0]", (81, 271, 11)),
            ("Last", "![r][Len(h[r])] = 9", (961, 2791, 17)),
        ] {
            let body = format!(
                r#"{APPEND}
          \/ /\ Len(h[r]) > 0
             /\ h' = [h EXCEPT {update}]"#
            );
            Case::new(name, &body, READERS).compiles(End::Pass, counts);
        }
    });
}

#[test]
fn invariants_can_update_an_interned_history() {
    on_checker_stack(|| {
        let body = format!(
            r#"{APPEND}
Inv == \A r \in Readers :
         Len(h[r]) > 0 => [h[r] EXCEPT ![1] = 0][1] = 0"#
        );
        Case::new("Inspect", &body, &format!("{READERS}\nINVARIANT Inv"))
            .compiles(End::Pass, (25, 41, 9));
    });
}

#[test]
fn absent_indices_skip_the_update_but_a_non_sequence_still_stops() {
    on_checker_stack(|| {
        let body = format!(
            r#"{APPEND}
          \/ h' = [h EXCEPT ![r][0] = 1 \div 0, ![r][Len(h[r]) + 1] = 1 \div 0]"#
        );
        Case::new("Outside", &body, READERS).compiles(End::Pass, (25, 91, 9));

        Case::new(
            "NotSeq",
            r"EXTENDS Naturals, Sequences
CONSTANT Readers
VARIABLE h
Init == h = [r \in Readers |-> <<1>>]
Next == \E r \in Readers :
          \/ h' = [h EXCEPT ![r] = [i \in Readers |-> 2]]
          \/ h' = [h EXCEPT ![r][1] = 0]",
            READERS,
        )
        .stops(End::Pass, Some((9, 37, 3)), Some(TrapReason::Unsupported));
    });
}

#[test]
fn an_integer_update_keeps_an_empty_function_of_any_form() {
    on_checker_stack(|| {
        let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE";
        Case::new(
            "EmptyForms",
            r"EXTENDS Integers
VARIABLES f, x
Init == x \in 0..2 /\ f \in {<<>>, [k \in {} |-> k], [k \in 1..0 |-> k]}
Next == x < 3 /\ x' = x + 1 /\ f' = [f EXCEPT ![x] = 1 \div 0]",
            cfg,
        )
        .compiles(End::Pass, (4, 6, 2));

        Case::new(
            "EmptiedForms",
            r"EXTENDS Integers
VARIABLES f, x
Init == x = 0 /\ f = [k \in 2..3 |-> k]
Next == \/ x = 0 /\ x' = 1 /\ f' = [k \in {3, 4} |-> k]
        \/ x = 1 /\ x' = 2 /\ f' = [k \in 5..4 |-> k]
        \/ x = 2 /\ x' = 3 /\ f' = [k \in {y \in {2, 3} : y > x + 1} |-> k]
        \/ x <= 3 /\ UNCHANGED x /\ f' = [f EXCEPT ![x] = 7]",
            cfg,
        )
        .compiles(End::Pass, (4, 8, 4));

        // TLC leaves an empty function of any form as it is at an integer
        Case::new(
            "RecordForm",
            r#"EXTENDS Integers
VARIABLES f, x
Init == x = 0 /\ f = [a |-> 1]
Next == \/ x = 0 /\ x' = 1 /\ f' = [k \in {y \in {"a"} : x > 0} |-> 1]
        \/ x = 1 /\ UNCHANGED x /\ f' = [f EXCEPT ![x] = 7]"#,
            cfg,
        )
        .compiles(End::Pass, (2, 3, 2));

        // a record with a field fails on the key
        Case::new(
            "FilledRecordForm",
            r#"EXTENDS Integers
VARIABLES f, x
Init == x = 1 /\ f \in {[a |-> 1], [k \in {} |-> 1]}
Next == x = 1 /\ UNCHANGED x /\ f' = [f EXCEPT ![x] = 7]"#,
            cfg,
        )
        .compiles(End::NextError, (2, 3, 1));
    });
}

#[test]
fn explicit_history_limits_keep_checked_element_slots() {
    on_checker_stack(|| {
        let case = histories();
        for (seq_words, no_auto_widen, expected) in
            [(Some(1), false, 2), (None, true, 4), (Some(3), true, 6)]
        {
            case.with_input(CPU, |input| {
                let opts = CompileOptions {
                    seq_words,
                    no_auto_widen,
                    ..CompileOptions::default()
                };
                let layout = infer_schema(analyze(input, opts).unwrap()).unwrap();
                let VarRepr::Function { range, .. } = &layout.plan().schema.vars[0].repr else {
                    panic!("expected a reader function")
                };
                let VarRepr::Seq { max_len, elem, .. } = &**range else {
                    panic!("expected checked element slots")
                };
                assert_eq!(*max_len, expected);
                assert_eq!(**elem, VarRepr::Interned);
            });
        }
    });
}

#[test]
fn gpu_histories_require_packed_elements() {
    on_checker_stack(|| {
        let gpu = CompileRequest::verdict(CompileTarget::Gpu);
        histories().with_input(gpu, |input| {
            let facts = analyze(input, CompileOptions::default()).unwrap();
            assert!(matches!(
                infer_schema(facts),
                Err(DeclineReason::InternedHandle { .. })
            ));
        });
        let case = Case::new(
            "Packed",
            r#"EXTENDS Naturals, Sequences
VARIABLE history
Init == history = [r \in {"a", "b"} |-> <<>>]
Next == /\ Len(history["a"]) < 10
        /\ history' = [history EXCEPT !["a"] = Append(@, TRUE)]"#,
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE",
        );
        case.with_input(gpu, |input| {
            let package = compile(input, CompileOptions::default()).unwrap();
            assert!(!package.plan().schema.uses_intern);
            GpuModule::try_from(package.lir().unwrap().clone()).expect("no arena calls");
        });
    });
}
