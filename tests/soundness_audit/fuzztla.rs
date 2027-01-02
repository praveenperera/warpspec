//! The FuzzTLA campaign's bug classes (#150): tuples of runtime sets lengthened past `Init`'s
//! length (#450), lambda functions TLC never forces (#457), finite sets compared with `Nat`,
//! `Int` and `Seq(Nat)` (#458), an error beside a violation (#459) and `SubSeq` outside its
//! sequence (#460), each once answered differently from TLC. A function wider than the compiler's
//! layout stops compilation before the search can append another element

use std::path::{Path, PathBuf};

use serde_json::{Value, json};

use crate::evaluation_order::{
    Answer, Decline as CompiledDecline, assert_answer, assert_verdict_declined,
    assert_verdict_everywhere, forces_compiled,
};
use crate::gen_error_class::transcript;
use crate::harness::{AUTO_COLD, counts, json, run};
use crate::support::{BACKENDS, Verdict, arg, assert_verdict, check_modes, tlc, write_spec};

/// Module `M`'s text around `body`
fn module(body: &str) -> String {
    format!("---- MODULE M ----\n{body}\n====\n")
}

/// Init, Next and Inv, with `TypeOK` checked first where the module defines it
fn cfg(body: &str) -> String {
    let typeok = if body.contains("TypeOK ==") {
        "INVARIANT TypeOK\n"
    } else {
        ""
    };
    format!("INIT Init\nNEXT Next\n{typeok}INVARIANT Inv\nCHECK_DEADLOCK FALSE\n")
}

/// Asserts each case gives TLC's verdict on every backend and storage mode
fn assert_cases(cases: &[(&str, &str, Verdict)]) {
    for (name, body, want) in cases {
        assert_verdict(name, &module(body), &cfg(body), &[], *want);
    }
}

/// #450: tuples of runtime sets lengthened by `\o` and `Append`, with TLC 2.19's verdicts
#[test]
fn runtime_set_tuples_grow_past_inits_length() {
    assert_cases(&[
        (
            "tuple_of_sets_cat",
            "EXTENDS Integers, Sequences\nVARIABLE x\nInit == x = <<{TRUE}>>\nNext == Len(x) < 3 /\\ x' = x \\o <<{FALSE}>>\nInv == TRUE",
            Verdict::Ok(3, 3),
        ),
        (
            "tuple_of_sets_append",
            "EXTENDS Integers, Sequences\nVARIABLE x\nInit == x = <<{TRUE}>>\nNext == Len(x) < 3 /\\ x' = Append(x, {TRUE})\nInv == TRUE",
            Verdict::Ok(3, 3),
        ),
        (
            "tuple_of_sets_inv",
            "EXTENDS Integers, Sequences\nVARIABLE x\nInit == x = <<{TRUE}>>\nNext == Len(x) < 3 /\\ x' = x \\o <<{TRUE}, {FALSE}>>\nInv == Len(x) < 3",
            Verdict::Violated(12, "Inv"),
        ),
        (
            "tuple_length",
            "EXTENDS Integers, Sequences\nVARIABLE x\nInit == x = <<TRUE, FALSE>>\nNext == x' = <<TRUE, FALSE, FALSE>>\nInv == TRUE",
            Verdict::Ok(2, 3),
        ),
        (
            "runtime_set_tuple_append",
            "EXTENDS Integers, Sequences\nVARIABLE x\nInit == x = <<{0}>>\nNext == Len(x) < 3 /\\ x' = Append(x, x[Len(x)] \\cup {Len(x)})\nInv == \\A i \\in 1..Len(x) : i \\in x[i] \\/ i = 1",
            Verdict::Violated(12, "Inv"),
        ),
    ]);
}

/// #457: lambda functions TLC leaves unforced in tuples, records, `DOMAIN` and operator arguments, beside reads that force them, with TLC 2.19's verdicts
#[test]
fn lambda_functions_fail_only_where_tlc_forces_them() {
    assert_cases(&[
        (
            "lazy_in_tuple",
            "EXTENDS Integers, TLC\nVARIABLE x\nInit == x = 0\nNext == x < 2 /\\ x' = <<x + 1, [t \\in BOOLEAN |-> (1 :> 1)[2]]>>[1]\nInv == TRUE",
            Verdict::Ok(3, 3),
        ),
        (
            "lazy_in_record_bracket",
            "EXTENDS Integers, TLC\nVARIABLE x\nInit == x = 0\nNext == x < 2 /\\ x' \\in [a |-> {x + 1}, b |-> [t \\in BOOLEAN |-> (1 :> 1)[2]]][\"a\"]\nInv == TRUE",
            Verdict::Ok(3, 3),
        ),
        (
            "lazy_in_op_arg",
            "EXTENDS Integers, TLC\nVARIABLE x\nOp(v, p) == x' \\in [a |-> {v}, b |-> [t \\in BOOLEAN |-> p]][\"a\"]\nInit == x = 0\nNext == x < 2 /\\ Op(x + 1, (1 :> 1)[2])\nInv == TRUE",
            Verdict::Ok(3, 3),
        ),
        (
            "lazy_domain",
            "EXTENDS Integers, TLC\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nInv == DOMAIN <<x, [t \\in BOOLEAN |-> (1 :> 1)[2]]>>[2] = BOOLEAN",
            Verdict::Ok(1, 2),
        ),
        (
            "lazy_apply_in_tuple",
            "EXTENDS Integers, TLC\nVARIABLE x\nInit == x = 0\nNext == x < 2 /\\ x' = <<x, [t \\in BOOLEAN |-> IF t THEN x + 1 ELSE (1 :> 1)[2]]>>[2][TRUE]\nInv == TRUE",
            Verdict::Ok(3, 3),
        ),
        (
            "record_dot_forces",
            "EXTENDS Integers, TLC\nVARIABLE x\nInit == x = 0\nNext == x < 2 /\\ x' = [a |-> x + 1, b |-> [t \\in BOOLEAN |-> (1 :> 1)[2]]].a\nInv == TRUE",
            Verdict::ErrorTrace(75, "x", &["0"]),
        ),
        (
            "lazy_forced_late",
            "EXTENDS Integers, TLC\nVARIABLE x\nInit == x = 0\nNext == x < 3 /\\ x' = IF x = 2 THEN [t \\in BOOLEAN |-> (1 :> 1)[2]][TRUE] ELSE x + 1\nInv == TRUE",
            Verdict::ErrorTrace(75, "x", &["0", "1", "2"]),
        ),
    ]);
}

#[derive(Clone, Copy)]
enum Decline {
    Registers,
    PrintedText,
}

fn assert_declined(at: &str, code: Option<i32>, v: &Value, why: Decline) {
    let (kind, reason, message) = match why {
        Decline::Registers => (
            "generation",
            "unsupported",
            "unsupported effect: the compilation is granted no effects",
        ),
        Decline::PrintedText => (
            "runner",
            "unsettled",
            "result depends on TLC's Java set enumeration order",
        ),
    };
    assert_eq!(code, Some(1), "{at}: {v}");
    assert_eq!(v["result"], "stopped", "{at}: {v}");
    assert_eq!(v["error"]["kind"], kind, "{at}: {v}");
    assert_eq!(v["error"]["reason"], reason, "{at}: {v}");
    assert_eq!(v["error"]["message"], message, "{at}: {v}");
    for answer in ["stats", "violation", "trace", "lasso_trace"] {
        assert!(v[answer].is_null(), "{at}: {v}");
    }
    assert_eq!(v["prints"], serde_json::json!([]), "{at}: {v}");
}

struct PickedCase {
    name: &'static str,
    body: &'static str,
    want: (u64, u64, u64),
    prints: &'static [&'static str],
    /// Why the forced compiled backends decline it
    declined: Decline,
}

const TUPLE_REGISTER: PickedCase = PickedCase {
    name: "TupleRegisterDomain",
    body: r"EXTENDS Integers, Sequences, TLC
VARIABLE x
Init == x = 0
ASSUME TLCSet(0, 0)
Next == x < 1 /\ x' = <<x, [t \in (IF TLCSet(0, TLCGet(0) + 1) THEN BOOLEAN ELSE {}) |-> TLCGet(0)]>>[2][TRUE]
Inv == x <= 1",
    want: (2, 2, 2),
    prints: &[],
    declined: Decline::Registers,
};

crate::support::case_tests! {
    /// Selecting a lazy function from a tuple or record literal evaluates its domains once, in
    /// TLC's order, and reuses them when applying the function or taking its `DOMAIN`
    picked_lazy_function_evaluates_domains_once, check_picked;
    tuple_register_domain => TUPLE_REGISTER,
    record_register_domain => PickedCase {
        name: "RecordRegisterDomain",
        body: r#"EXTENDS Integers, Sequences, TLC
VARIABLE x
Init == x = 0
ASSUME TLCSet(0, 0)
Next == x < 1 /\ x' = [a |-> x, b |-> [t \in (IF TLCSet(0, TLCGet(0) + 1) THEN BOOLEAN ELSE {}) |-> TLCGet(0)]]["b"][TRUE]
Inv == x <= 1"#,
        want: (2, 2, 2),
        prints: &[],
        declined: Decline::Registers,
    },
    multi_var_register_domain => PickedCase {
        name: "MultiVarRegisterDomain",
        body: r"EXTENDS Integers, Sequences, TLC
VARIABLE x
Init == x = 0
ASSUME TLCSet(0, 0)
Next == x < 1 /\ x' = <<x, [a \in (IF TLCSet(0, TLCGet(0) + 1) THEN {1} ELSE {}), b \in (IF TLCSet(0, TLCGet(0) + 10) THEN {2} ELSE {}) |-> TLCGet(0)]>>[2][1, 2]
Inv == x \in {0, 11}",
        want: (2, 2, 2),
        prints: &[],
        declined: Decline::Registers,
    },
    nested_picked_register_domain => PickedCase {
        name: "NestedPickedRegisterDomain",
        body: r#"EXTENDS Integers, Sequences, TLC
VARIABLE x
Init == x = 0
ASSUME TLCSet(0, 0)
Next == x < 1 /\ x' = <<x, [r |-> [t \in (IF TLCSet(0, TLCGet(0) + 1) THEN BOOLEAN ELSE {}) |-> TLCGet(0)]]["r"]>>[2][TRUE]
Inv == x <= 1"#,
        want: (2, 2, 2),
        prints: &[],
        declined: Decline::Registers,
    },
    trailing_element_before_body => PickedCase {
        name: "TrailingElementBeforeBody",
        body: r"EXTENDS Integers, Sequences, TLC
VARIABLE x
Init == x = 0
ASSUME TLCSet(0, 0)
Next == x < 1 /\ x' = <<[t \in (IF TLCSet(0, TLCGet(0) + 1) THEN BOOLEAN ELSE {}) |-> TLCGet(0)], TLCSet(0, TLCGet(0) * 10)>>[1][TRUE]
Inv == x \in {0, 10}",
        want: (2, 2, 2),
        prints: &[],
        declined: Decline::Registers,
    },
    multi_var_picked_domain => PickedCase {
        name: "MultiVarPickedDomain",
        body: r"EXTENDS Integers, Sequences, TLC
VARIABLE x
Init == x = 0
ASSUME TLCSet(0, 0)
Next == x < 1 /\ DOMAIN <<x, [a \in (IF TLCSet(0, TLCGet(0) + 1) THEN {1} ELSE {}), b \in (IF TLCSet(0, TLCGet(0) + 10) THEN {2} ELSE {}) |-> (1 :> 1)[2]]>>[2] = {1} \X {2} /\ x' = TLCGet(0)
Inv == x \in {0, 11}",
        want: (2, 2, 2),
        prints: &[],
        declined: Decline::Registers,
    },
    if_picked_register_domain => PickedCase {
        name: "IfPickedRegisterDomain",
        body: r"EXTENDS Integers, Sequences, TLC
VARIABLE x
Init == x = 0
ASSUME TLCSet(0, 0)
Next == x < 1 /\ x' = <<x, IF TLCSet(0, TLCGet(0) + 1) THEN [t \in (IF TLCSet(0, TLCGet(0) + 10) THEN BOOLEAN ELSE {}) |-> TLCGet(0)] ELSE [t \in {} |-> 0]>>[2][TRUE]
Inv == x \in {0, 11}",
        want: (2, 2, 2),
        prints: &[],
        declined: Decline::Registers,
    },
    except_picked_register_domain => PickedCase {
        name: "ExceptPickedRegisterDomain",
        body: r"EXTENDS Integers, Sequences, TLC
VARIABLE x
Init == x = 0
ASSUME TLCSet(0, 0)
Next == x < 1 /\ x' = <<x, [[t \in (IF TLCSet(0, TLCGet(0) + 1) THEN BOOLEAN ELSE {}) |-> TLCGet(0)] EXCEPT ![FALSE] = 99]>>[2][TRUE]
Inv == x <= 1",
        want: (2, 2, 2),
        prints: &[],
        declined: Decline::Registers,
    },
    confirm_except_at_rewrap => PickedCase {
        name: "ConfirmExceptAtRewrap",
        body: r"EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLE x
ASSUME TLCSet(0, 0)
Init == x = 0
Next == x = 0 /\ x' =
  <<[[t \in {1} |->
       [s \in (IF TLCSet(0, TLCGet(0) + 1) THEN {1} ELSE {}) |-> TLCGet(0)]]
      EXCEPT ![1] = IF x = 0 THEN @ ELSE @], 0>>[1][1][1]
Inv == x <= 1",
        want: (2, 2, 2),
        prints: &[],
        declined: Decline::Registers,
    },
    except_at_case_rewrap => PickedCase {
        name: "ExceptAtCaseRewrap",
        body: r"EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLE x
ASSUME TLCSet(0, 0)
Init == x = 0
Next == x = 0 /\ x' =
  <<[[t \in {1} |->
       [s \in (IF TLCSet(0, TLCGet(0) + 1) THEN {1} ELSE {}) |-> TLCGet(0)]]
      EXCEPT ![1] = CASE x = 0 -> @ [] OTHER -> @], 0>>[1][1][1]
Inv == x <= 1",
        want: (2, 2, 2),
        prints: &[],
        declined: Decline::Registers,
    },
    except_at_materialized => PickedCase {
        name: "ExceptAtMaterialized",
        body: r"EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLE x
ASSUME TLCSet(0, 0)
Init == x = 0
Next == x = 0 /\ x' =
  ([[t \in {1} |->
       [s \in (IF TLCSet(0, TLCGet(0) + 1) THEN {1} ELSE {}) |-> TLCGet(0)]]
      EXCEPT ![1] = IF x = 0 THEN @ ELSE @][1])[1]
Inv == x <= 1",
        want: (2, 2, 2),
        prints: &[],
        declined: Decline::Registers,
    },
    tuple_print_domain => PickedCase {
        name: "TuplePrintDomain",
        body: r#"EXTENDS Integers, Sequences, TLC
VARIABLE x
Init == x = 0
Next == x < 1 /\ x' = <<x, [t \in Print(<<"domain", x>>, BOOLEAN) |-> x + 1]>>[2][TRUE]
Inv == x <= 1"#,
        want: (2, 2, 2),
        prints: &[r#"<<"domain", 0>>  {FALSE, TRUE}"#],
        declined: Decline::PrintedText,
    },
    record_print_domain => PickedCase {
        name: "RecordPrintDomain",
        body: r#"EXTENDS Integers, Sequences, TLC
VARIABLE x
Init == x = 0
Next == x < 1 /\ x' = [a |-> x, b |-> [t \in Print(<<"domain", x>>, BOOLEAN) |-> x + 1]]["b"][TRUE]
Inv == x <= 1"#,
        want: (2, 2, 2),
        prints: &[r#"<<"domain", 0>>  {FALSE, TRUE}"#],
        declined: Decline::PrintedText,
    },
}

const PICKED_CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

fn write_picked(dir: &Path, case: &PickedCase) -> (PathBuf, PathBuf) {
    let tla = format!("---- MODULE {} ----\n{}\n====\n", case.name, case.body);
    write_spec(dir, case.name, &tla, PICKED_CFG)
}

fn check_picked(case: PickedCase) {
    let dir = tempfile::tempdir().expect("a temp dir");
    let (spec, conf) = write_picked(dir.path(), &case);
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        let out = run(&[
            "check",
            arg(&spec),
            arg(&conf),
            "--cpu",
            "--cpu-backend",
            backend,
            "--threads",
            "1",
            "--json",
        ]);
        let v = json(&out);
        let at = format!("{} {backend}", case.name);
        if forces_compiled(backend) {
            assert_declined(&at, out.status.code(), &v, case.declined);
            continue;
        }
        let want = Answer::passed(case.want).printing(case.prints);
        assert_answer(&at, out.status.code(), &v, &want);
    }
}

#[test]
fn picked_lazy_function_evaluates_domains_once_trace_and_tool() {
    let dir = tempfile::tempdir().expect("a temp dir");
    write_picked(dir.path(), &TUPLE_REGISTER);

    // the search finds 1, but TLC rebuilds 2 and can print only the initial state
    // and that `warpspec tlc -tool` passes the `Inv == x <= 1` check too
    let trace_body = r"EXTENDS Integers, Sequences, TLC
VARIABLE x
Init == x = 0
ASSUME TLCSet(0, 0)
Next == x < 1 /\ x' = <<x, [t \in (IF TLCSet(0, TLCGet(0) + 1) THEN BOOLEAN ELSE {}) |-> TLCGet(0)]>>[2][TRUE]
Inv == x = 0";
    let (trace_spec, trace_cfg) = write_spec(
        dir.path(),
        "TupleRegisterTrace",
        &format!("---- MODULE TupleRegisterTrace ----\n{trace_body}\n====\n"),
        PICKED_CFG,
    );
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        let out = run(&[
            "check",
            arg(&trace_spec),
            arg(&trace_cfg),
            "--cpu",
            "--cpu-backend",
            backend,
            "--threads",
            "1",
            "--json",
        ]);
        let v = json(&out);
        if forces_compiled(backend) {
            assert_declined(backend, out.status.code(), &v, Decline::Registers);
        } else {
            assert_answer(
                backend,
                out.status.code(),
                &v,
                &Answer::violated("Inv", (2, 2, 2), &[json!({"x":"0"}), json!({"x":"1"})]),
            );
        }
        let Some((code, text)) = transcript(dir.path(), backend, &["TupleRegisterTrace"]) else {
            continue;
        };
        assert_eq!(code, Some(12), "{backend}: {text}");
        assert!(
            text.contains("Error: Invariant Inv is violated.")
                && text.contains("Error: TLC could not recover the next state.")
                && text.contains("The depth of the complete state graph search is 2."),
            "{text}"
        );
        assert!(
            text.contains("2 states generated, 2 distinct states found, 0 states left on queue."),
            "{text}"
        );
        assert_eq!(
            text.lines()
                .filter(|l| l.starts_with("x = "))
                .collect::<Vec<_>>(),
            ["x = 0"],
            "{text}"
        );
    }
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        let Some((code, text)) = transcript(dir.path(), backend, &["-tool", TUPLE_REGISTER.name])
        else {
            continue;
        };
        assert_eq!(code, Some(0), "{backend}: {text}");
        assert!(
            text.contains("2 states generated, 2 distinct states found"),
            "{backend}: {text}"
        );
    }
}

/// #458: finite sets compared with `Nat`, `Int` and `Seq(Nat)`, which TLC fails on unless it decides first, with TLC 2.19's verdicts
#[test]
fn finite_sets_compared_with_infinite_ones_fail_as_tlc_does() {
    let body = "EXTENDS Naturals, Sequences\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nInv == {Nat, {}} = {{}}";
    assert_verdict_declined(
        "nat_set_eq",
        &module(body),
        &cfg(body),
        CompiledDecline::InfiniteSet,
        Answer::invariant_error(75, "Inv", (1, 1, 1), &[json!({"x":"0"})]),
    );
    assert_cases(&[
        (
            "nat_member",
            "EXTENDS Naturals, Sequences\nVARIABLE x\nInit == x = {0}\nNext == UNCHANGED x\nInv == x \\in {Nat, {0}}",
            Verdict::Error(75),
        ),
        (
            "nat_member_decided_first",
            "EXTENDS Naturals, Sequences\nVARIABLE x\nInit == x = {0}\nNext == UNCHANGED x\nInv == x \\in {{0}, Nat}",
            Verdict::Ok(1, 2),
        ),
        (
            "empty_in_nat_set",
            "EXTENDS Naturals, Sequences\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nInv == {} \\in {Nat, {1}}",
            Verdict::Error(75),
        ),
        (
            "typed_set_not_in_nat",
            "EXTENDS Naturals\nVARIABLE x\nTypeOK == x \\in SUBSET {0, 1}\nInit == x \\in {{0}, {1}}\nNext == UNCHANGED x\nInv == x \\notin {Nat, {2}}",
            Verdict::Error(75),
        ),
        (
            "tuple_not_in_seq_nat",
            "EXTENDS Naturals, Sequences\nVARIABLE x\nInit == x \\in {0, 1}\nNext == UNCHANGED x\nInv == <<x>> \\notin {Seq(Nat), {<<1>>}}",
            Verdict::Error(75),
        ),
        (
            "int_eq_in_next",
            "EXTENDS Integers\nVARIABLE x\nInit == x = {0}\nNext == x = Int /\\ UNCHANGED x\nInv == TRUE",
            Verdict::ErrorTrace(75, "x", &["{0}"]),
        ),
    ]);
}

fn initial_comparison((body, state): (&str, &str)) {
    for backend in crate::harness::active_backends(&[AUTO_COLD, "interp", "jit", "rustc"]) {
        for (at, (code, v)) in check_modes(&module(body), &cfg(body), &[], backend) {
            assert_answer(
                &at,
                code,
                &v,
                &Answer::invariant_error(75, "Inv", (1, 2, 1), &[json!({"x":state})]),
            );
        }
    }
}

crate::support::case_tests!(
    initial_set_comparison, initial_comparison;
    runtime_set_eq_nat => ("EXTENDS Naturals, Sequences\nVARIABLE x\nInit == x \\in {{0}, {1}}\nNext == UNCHANGED x\nInv == x # Nat", "{0}"),
    runtime_set_in_seq_nat => ("EXTENDS Naturals, Sequences\nVARIABLE x\nInit == x \\in {{<<0>>}, {<<1>>}}\nNext == UNCHANGED x\nInv == x \\in {Seq(Nat), {<<0>>}}", "{<<0>>}"),
);

/// #459: an error and a violation TLC meets in one level or one Init, settled in TLC's order, with TLC 2.19's verdicts
#[test]
fn an_error_beside_a_violation_follows_tlcs_order() {
    assert_cases(&[
        (
            "action_error_first",
            "EXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x = 0 /\\ (x' = <<1>>[2] \\/ x' = 1)\nInv == x # 1",
            Verdict::ErrorTrace(75, "x", &["0"]),
        ),
        (
            "action_violation_first",
            "EXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x = 0 /\\ (x' = 1 \\/ x' = <<1>>[2])\nInv == x # 1",
            Verdict::Violated(12, "Inv"),
        ),
        (
            "case_init",
            "EXTENDS Integers\nVARIABLE x\nInit == x \\in {TRUE, FALSE}\nNext == UNCHANGED x\nInv == CASE x -> FALSE",
            Verdict::Error(75),
        ),
        (
            "error_first_init",
            "EXTENDS Integers\nVARIABLE x\nInit == x \\in 1..3\nNext == UNCHANGED x\nInv == IF x = 1 THEN <<1>>[2] = 1 ELSE FALSE",
            Verdict::Error(75),
        ),
        (
            "error_first_successor",
            "EXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x' \\in {1, 2}\nInv == IF x = 1 THEN <<1>>[2] = 1 ELSE x # 2",
            Verdict::ErrorTrace(76, "x", &["0", "1"]),
        ),
    ]);
}

/// #460: `SubSeq` outside its sequence, the Sequences module's error, with TLC 2.19's verdicts
#[test]
fn subseq_outside_its_sequence_is_the_sequences_modules_error() {
    assert_cases(&[
        (
            "subseq_init",
            "EXTENDS Integers, Sequences\nVARIABLE x\nInit == x \\in {<<>>, <<1>>}\nNext == UNCHANGED x\nInv == Len(SubSeq(x, 1, 2)) <= 1",
            Verdict::Error(75),
        ),
        (
            "subseq_low",
            "EXTENDS Integers, Sequences\nVARIABLE x\nInit == x = <<1>>\nNext == UNCHANGED x\nInv == SubSeq(x, 0, 1) = <<>>",
            Verdict::Error(75),
        ),
        (
            "subseq_next",
            "EXTENDS Integers, Sequences\nVARIABLE x\nInit == x = <<1>>\nNext == x' = SubSeq(x, 1, 2)\nInv == TRUE",
            Verdict::ErrorTrace(255, "x", &["<<1>>"]),
        ),
        (
            "subseq_successor",
            "EXTENDS Integers, Sequences\nVARIABLE x\nInit == x = <<1, 2>>\nNext == x' = <<1>>\nInv == Len(SubSeq(x, 1, 2)) <= 2",
            Verdict::ErrorTrace(76, "x", &["<<1, 2>>", "<<1>>"]),
        ),
        (
            "subseq_empty_range",
            "EXTENDS Integers, Sequences\nVARIABLE x\nInit == x = <<1>>\nNext == UNCHANGED x\nInv == SubSeq(x, 3, 2) = <<>>",
            Verdict::Ok(1, 2),
        ),
    ]);
}

/// An initial value outside the set an invariant types the variable with is that invariant's
/// violation, as TLC reports it (exit 12), rather than a refusal to encode it
#[test]
fn an_initial_value_outside_its_invariants_set_fails_the_invariant() {
    assert_cases(&[
        (
            "init_outside_typed_enum",
            "EXTENDS Integers\nVARIABLE x\nTypeOK == x \\in {\"a\", \"b\"}\nInit == x \\in {\"a\", \"c\"}\nNext == UNCHANGED x\nInv == TRUE",
            Verdict::Violated(12, "TypeOK"),
        ),
        (
            "init_outside_typed_set",
            "EXTENDS Integers\nVARIABLE x\nTypeOK == x \\in SUBSET {1, 2}\nInit == x = {1, 3}\nNext == UNCHANGED x\nInv == TRUE",
            Verdict::Violated(12, "TypeOK"),
        ),
    ]);
}

/// The initial function has 101 keys
const LONG: &str = "EXTENDS Naturals, Sequences
VARIABLE s
TypeOK == s \\in Seq(0..1023)
Init == s = [i \\in 1..101 |-> 1023]
Next == s' = Append(s, 1023)
Bound == Len(s) <= 101
Inv == Len(s) <= 101";

const LONG_CFG: &str = "INIT Init\nNEXT Next\nINVARIANT TypeOK\nINVARIANT Inv\nCONSTRAINT Bound\nCHECK_DEADLOCK FALSE\n";

/// Every engine reaches the violation on the pruned successor
#[test]
fn a_function_over_101_keys_grows_by_one() {
    let state = |len| json!({"s":format!("<<{}>>", vec!["1023"; len].join(", "))});
    let want = [state(101), state(102)];
    let want = Answer::violated("Inv", (1, 2, 1), &want);
    assert_verdict_everywhere("101 keys", &module(LONG), LONG_CFG, want);
}

/// Each step nests the tuple once more, so no layout of the compiler holds every value
const LIMIT: &str = "EXTENDS Naturals
VARIABLE s
Init == s = <<>>
Next == s' = <<s>>
Bound == s # <<<<<<<<>>>>>>>>
Inv == s # <<<<<<<<>>>>>>>>";

const LIMIT_CFG: &str =
    "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTRAINT Bound\nCHECK_DEADLOCK FALSE\n";

/// Automatic selection and the interpreter reach the violation on the pruned successor
#[test]
fn an_encoding_limit_stops_with_exit_1() {
    const REASON: &str = "layout limit: bit width overflow multiplying ";
    let state = |depth| json!({"s": "<<".repeat(depth) + &">>".repeat(depth)});
    assert_verdict_declined(
        "encoding limit",
        &module(LIMIT),
        LIMIT_CFG,
        CompiledDecline::Generation(REASON),
        Answer::violated("Inv", (3, 4, 3), &[1, 2, 3, 4].map(state)),
    );
    let dir = tempfile::tempdir().expect("a temp dir");
    let (tla, cfg) = write_spec(dir.path(), "M", &module(LIMIT), LIMIT_CFG);
    for backend in BACKENDS.into_iter().filter(|b| *b != AUTO_COLD) {
        let base = [
            "check",
            arg(&tla),
            arg(&cfg),
            "--cpu",
            "--cpu-backend",
            backend,
        ];
        let out = run(&base);
        let text = String::from_utf8_lossy(&out.stdout).to_string()
            + &String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(1), "{backend}: {text}");
        assert!(text.contains(REASON), "{backend}: {text}");
        let (code, text) = tlc(dir.path(), backend, &["-tool", "M"]);
        assert_eq!(code, Some(1), "{backend}: {text}");
        assert!(
            text.contains("@!@!@STARTMSG 1000:1 @!@!@") && text.contains(REASON),
            "{backend}: {text}"
        );
        assert!(
            !text.contains("Invariant Inv is violated"),
            "{backend}: {text}"
        );
    }
}

/// End-to-end CLI exit-code and count parity for held lazy sets (Github1487), lazy filter
/// forced by PrintT (Github179c), unprintable unsorted model-value set in Init (Github696b),
/// `<<A>>_v` inside ENABLED, `[][A]_v` evaluation error, and initial liveness-atom Pass-2 replay.
#[test]
fn tier0_lazy_sets_and_property_errors_match_tlc_exits() {
    let dir = tempfile::tempdir().expect("temp dir");

    // Held lazy UNION and \cup with duplicates under VIEW (Github1487 pattern): exit 0, (256, 256, 4)
    let g1487 = r"---- MODULE G1487 ----
EXTENDS Naturals
VARIABLES sub, uni, cup, cap, dif, fcns, rcds, tups, pred, fcn, i, k
Init == /\ sub = SUBSET {0, 1}
        /\ uni = UNION SUBSET {0, 1}
        /\ cup = (SUBSET {0, 1}) \cup SUBSET {2}
        /\ cap = (SUBSET {0, 1}) \cap SUBSET {1, 2}
        /\ dif = (SUBSET {0, 1}) \ SUBSET {1}
        /\ fcns = [{0, 1} -> {0, 1}]
        /\ rcds = [a : {0, 1}]
        /\ tups = {0, 1} \X {0, 1}
        /\ pred = {x \in SUBSET {0, 1} : 0 \notin x}
        /\ fcn = [x \in SUBSET {0, 1} |-> x]
        /\ i = 0
        /\ k \in 1..64
Next == i < 3 /\ i' = i + 1 /\ UNCHANGED <<sub, uni, cup, cap, dif, fcns, rcds, tups, pred, fcn, k>>
View == <<i, k>>
Inv == /\ {0} \in sub /\ {2} \notin sub
       /\ 1 \in uni /\ 2 \notin uni
       /\ {2} \in cup /\ {0, 2} \notin cup
       /\ {1} \in cap /\ {0} \notin cap
       /\ {0} \in dif /\ {1} \notin dif
       /\ [x \in {0, 1} |-> 0] \in fcns /\ [x \in {0, 1} |-> 2] \notin fcns
       /\ [a |-> 1] \in rcds /\ [a |-> 2] \notin rcds
       /\ <<0, 1>> \in tups /\ <<1, 2>> \notin tups
       /\ {1} \in pred /\ {0} \notin pred
       /\ \A x \in DOMAIN fcn : fcn[x] = x
====
";
    let (tla, conf) = write_spec(
        dir.path(),
        "G1487",
        g1487,
        "INIT Init\nNEXT Next\nVIEW View\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    );
    for backend in ["interp", AUTO_COLD] {
        let out = run(&[
            "check",
            arg(&tla),
            arg(&conf),
            "--cpu",
            "--cpu-backend",
            backend,
            "--json",
        ]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(0), "G1487 {backend}: {v}");
        assert_eq!(counts(&v), (256, 256, 4), "G1487 {backend}: {v}");
    }

    // Lazy filter forced by PrintT in Next (Github179c pattern): exit 75, (1, 1, 1)
    let g179c = r"---- MODULE G179c ----
EXTENDS TLC, Naturals
VARIABLE v
Max(s) == {x \in s : \A y \in s : x >= y}
sillyExpr == {s \in SUBSET {1, 2, 3, 4} : \A x \in s : IF x = Max(s) THEN TRUE ELSE (x + 1) \in s}
Init == v = 0
Next == PrintT(sillyExpr) = FALSE /\ v' = v
====
";
    let (tla, conf) = write_spec(dir.path(), "G179c", g179c, "INIT Init\nNEXT Next\n");
    for backend in ["interp", AUTO_COLD] {
        let out = run(&[
            "check",
            arg(&tla),
            arg(&conf),
            "--cpu",
            "--cpu-backend",
            backend,
            "--json",
        ]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(75), "G179c {backend}: {v}");
        assert_eq!(v["result"], "error", "G179c {backend}: {v}");
        assert_eq!(v["stopped_bfs"]["distinct"], 1, "G179c {backend}: {v}");
        assert_eq!(v["stopped_bfs"]["generated"], 1, "G179c {backend}: {v}");
    }

    // Unsorted SetEnumValue of differently-typed model values in Init (Github696b pattern):
    // exit 255 with no closing totals
    let g696b = r#"---- MODULE G696b ----
EXTENDS Integers, TLCExt
VARIABLE v
Init == v = {TLCModelValue("A_a"), TLCModelValue("B_a")}
Next == UNCHANGED v
Inv == TLCModelValue("B_a") \in v
====
"#;
    let (tla, conf) = write_spec(
        dir.path(),
        "G696b",
        g696b,
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    );
    for backend in ["interp", AUTO_COLD] {
        let out = run(&[
            "check",
            arg(&tla),
            arg(&conf),
            "--cpu",
            "--cpu-backend",
            backend,
            "--json",
        ]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(255), "G696b {backend}: {v}");
        assert_eq!(v["result"], "error", "G696b {backend}: {v}");
        assert!(v["stopped_bfs"].is_null(), "G696b {backend}: {v}");
    }

    // Incomplete initial state reached during Pass-2 replay after an initial liveness-atom error:
    // TLC exits 255 with the partial initial state (`x = null`).
    let replay_incomplete = r"---- MODULE ReplayIncomplete ----
EXTENDS Sequences
VARIABLE x
Init == x = 0 \/ TRUE
Next == UNCHANGED x
Prop == <>(Head(<<>>) = x)
====
";
    let (tla, conf) = write_spec(
        dir.path(),
        "ReplayIncomplete",
        replay_incomplete,
        "INIT Init\nNEXT Next\nPROPERTY Prop\nCHECK_DEADLOCK FALSE\n",
    );
    for backend in ["interp", AUTO_COLD] {
        let out = run(&[
            "check",
            arg(&tla),
            arg(&conf),
            "--cpu",
            "--cpu-backend",
            backend,
            "--json",
        ]);
        let v = json(&out);
        assert_eq!(
            out.status.code(),
            Some(255),
            "ReplayIncomplete {backend}: {v}"
        );
        assert_eq!(v["result"], "error", "ReplayIncomplete {backend}: {v}");
        let trace = v["trace"].to_string();
        assert!(
            trace.contains("null"),
            "ReplayIncomplete {backend}: expected partial state trace, got {v}"
        );
    }

    // only TLC arithmetic overflows before the property can fail
    let act_ovf = r"---- MODULE ActPropOvf ----
EXTENDS Integers
VARIABLE x
Init == x = 1
Next == x' = 2
Prop == [][x' + 2147483647 = 0]_x
====
";
    let (tla, conf) = write_spec(
        dir.path(),
        "ActPropOvf",
        act_ovf,
        "INIT Init\nNEXT Next\nPROPERTY Prop\nCHECK_DEADLOCK FALSE\n",
    );
    for tlc_ints in [false, true] {
        for backend in ["interp", AUTO_COLD] {
            let mut args = vec![
                "check",
                arg(&tla),
                arg(&conf),
                "--cpu",
                "--cpu-backend",
                backend,
                "--json",
            ];
            if tlc_ints {
                args.push("--tlc-ints");
            }
            let out = run(&args);
            let v = json(&out);
            assert_eq!(
                out.status.code(),
                Some(if tlc_ints { 255 } else { 13 }),
                "ActPropOvf tlc_ints={tlc_ints} {backend}: {v}"
            );
            assert_eq!(
                v["result"],
                if tlc_ints { "error" } else { "violation" },
                "ActPropOvf tlc_ints={tlc_ints} {backend}: {v}"
            );
        }
    }
}
