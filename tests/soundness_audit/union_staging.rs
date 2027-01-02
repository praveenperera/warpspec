//! A union whose operands TLC holds differently in the arms of a conditional stages each
//! operand once, in the order TLC evaluates it, so a register write, print or assertion in
//! one operand is seen by the other's condition as TLC sees it, and never runs twice or not
//! at all. A probe of whether the generator can build an operand undoes its effects. A name
//! the spec defines, such as its own `Nat` or `Seq`, is never taken for TLC's lazy set.
//! Every verdict, count, trace and print here was confirmed with TLC 2026.11.28

use serde_json::json as state_json;

use crate::evaluation_order::{self, assert_answer, assert_declined, forces_compiled};
use crate::gen_error_class::{Answer, assert_answers};
use crate::harness::{counts, json, run};
use crate::support::{
    BACKENDS, Verdict, arg, assert_verdict, assert_verdict_past, check_modes, write_spec,
};

/// A spec over `x` from 0, with `next` as its action and `body` after it
fn spec(next: &str, body: &str) -> String {
    format!(
        "---- MODULE M ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\nNext == {next}\n{body}\n====\n"
    )
}

/// Why the compiler declines a membership in a union with an operand TLC may hold lazily
const LAZY_FORM: &str = "membership in a set whose lazy TLC form the syntax does not tell";

const INV_CFG: &str = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANT Inv\n";

const NO_INV_CFG: &str = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";

/// Asserts the exact search on each CPU backend gives `want` and prints `prints`, in order
fn assert_prints(what: &str, tla: &str, cfg: &str, want: Verdict, prints: &[&str]) {
    for b in BACKENDS {
        let dir = tempfile::tempdir().expect("temp dir");
        let (spec, conf) = write_spec(dir.path(), "M", tla, cfg);
        let out = run(&[
            "check",
            arg(&spec),
            arg(&conf),
            "--cpu",
            "--cpu-backend",
            b,
            "--json",
        ]);
        let (code, v) = (out.status.code(), json(&out));
        let at = format!("{what} on {b}");
        match want {
            Verdict::Ok(distinct, generated) => {
                assert_eq!(code, Some(0), "{at}: {v}");
                let (d, g, _) = counts(&v);
                assert_eq!((d, g), (distinct, generated), "{at}: {v}");
            }
            Verdict::ErrorTrace(exit, var, states) => {
                assert_eq!(code, Some(exit), "{at}: {v}");
                let trace: Vec<&str> = v["trace"]
                    .as_array()
                    .unwrap_or_else(|| panic!("{at}: no trace: {v}"))
                    .iter()
                    .map(|s| s["tla"][var].as_str().unwrap_or_default())
                    .collect();
                assert_eq!(trace, states, "{at}: {v}");
            }
            other => panic!("{at}: assert_prints takes no {other:?}"),
        }
        let got: Vec<&str> = v["prints"]
            .as_array()
            .unwrap_or_else(|| panic!("{at}: no prints: {v}"))
            .iter()
            .map(|p| p.as_str().unwrap_or_default())
            .collect();
        assert_eq!(got, prints, "{at}: {v}");
    }
}

/// Checks the exact oracle answer and any verified refusal from a forced compiled search.
fn assert_union_case(
    what: &str,
    tla: &str,
    want: &evaluation_order::Answer<'_>,
    decline: Option<evaluation_order::Decline>,
) {
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        for (mode, (code, v)) in check_modes(tla, INV_CFG, &[], backend) {
            let at = format!("{what} on {mode}");
            if let Some(why) = decline.filter(|_| forces_compiled(backend) && code == Some(1)) {
                assert_declined(&at, code, &v, why);
            } else {
                assert_answer(&at, code, &v, want);
            }
        }
    }
}

/// A union's left operand runs before the right operand's condition, which reads the
/// register it sets: TLC stops on `"a" \in Nat` (exit 75, naming no state) where reading the
/// stale register would pass, and passes (2 distinct, 3 generated) where it would stop.
/// A compiled search asked for by name may decline the union, as it does one without effects
#[test]
fn a_union_runs_its_left_operand_before_the_right_condition() {
    let first_error = evaluation_order::Answer::invariant_error(75, "Inv", (1, 1, 1), &[]);
    let pass = evaluation_order::Answer::passed((2, 3, 2));
    let kind = Some(evaluation_order::Decline::Identity(
        "a member of another kind than those of a set TLC may not have listed",
    ));
    let arms = Some(evaluation_order::Decline::Runner(
        "unsupported builtin in compiled model",
    ));
    let lazy = Some(evaluation_order::Decline::Identity(LAZY_FORM));
    for (what, next, body, want, decline) in [
        (
            "cup_reg_false_success",
            "x' = x",
            "ASSUME TLCSet(1, 1)\nLeft == IF TLCSet(1, x) THEN {} ELSE {}\nRight == IF TLCGet(1) = x THEN Nat ELSE {\"a\"}\nInv == \"a\" \\in (Left \\cup Right)",
            first_error,
            kind,
        ),
        (
            "cup_reg_pass",
            "x' = 1 - x",
            "ASSUME TLCSet(1, 0)\nLeft == IF TLCSet(1, x) THEN {} ELSE {}\nRight == IF TLCGet(1) = x THEN {\"a\"} ELSE Nat\nInv == \"a\" \\in (Left \\cup Right)",
            pass,
            kind,
        ),
        // a named left operand sets the register in both arms of the right one's runtime
        // condition, which a value reused from the first arm would skip
        (
            "a_arm_reg",
            "x' = 1 - x",
            "ASSUME TLCSet(1, 0)\nLeft == IF TLCSet(1, x + 10) THEN {0} ELSE {1}\nRight == IF x = 0 THEN Nat ELSE {0}\nInv == /\\ 0 \\in (Left \\cup Right)\n       /\\ TLCGet(1) = x + 10",
            pass,
            arms,
        ),
        // a split left operand runs before a named right one, which sets the register once
        (
            "split_left_named_right",
            "x' = 1 - x",
            "RightReg == IF TLCSet(1, x) THEN {5} ELSE {5}\nInv == /\\ 0 \\in ((IF x = 0 THEN Nat ELSE {0}) \\cup RightReg)\n       /\\ TLCGet(1) = x",
            pass,
            lazy,
        ),
    ] {
        let tla = spec(next, body);
        assert_union_case(what, &tla, &want, decline);
    }
    // in an ASSUME the left operand's write is seen by the right one's condition, so the
    // `{TRUE}` arm finds TRUE without testing `SUBSET {1}`
    assert_verdict(
        "right_cond_eval_stale_lazy",
        &spec(
            "x' = 1",
            "ASSUME TLCSet(1, 0)\nASSUME TRUE \\in ({IF TLCSet(1, 1) THEN FALSE ELSE FALSE} \\cup (IF TLCGet(1) = 1 THEN {TRUE} ELSE SUBSET {1}))\nASSUME TLCGet(1) = 1",
        ),
        NO_INV_CFG,
        &[],
        Verdict::Ok(2, 3),
    );
}

/// What a union's operands print comes in TLC's order, left operand first, once per
/// evaluation: an ASSUME prints `left` then `right`, and an invariant prints each operand
/// for each state, also the named left operand in the arm of the right one's condition
/// taken second. A compiled search asked for by name may decline the union, as it does one
/// without effects
#[test]
fn a_union_prints_its_operands_once_in_order() {
    let what = "right_cond_eval_print";
    let tla = spec(
        "x' = 1",
        "ASSUME TRUE \\in ({Print(\"left\", TRUE)} \\cup (IF Print(\"right\", TRUE) THEN {TRUE} ELSE Nat))",
    );
    let printed = ["\"left\"  TRUE", "\"right\"  TRUE"];
    assert_prints(what, &tla, NO_INV_CFG, Verdict::Ok(2, 3), &printed);
    let answer = Answer::new(0, (2, 3, 2)).prints(&printed);
    assert_answers(what, &tla, NO_INV_CFG, &[], &answer);
    let pass = evaluation_order::Answer::passed((2, 3, 2));
    let arms = Some(evaluation_order::Decline::Runner(
        "unsupported builtin in compiled model",
    ));
    for (what, body, prints, decline) in [
        (
            "cup_order",
            "Left == IF PrintT(<<\"left-\", x>>) THEN {0} ELSE {1}\nRight == IF PrintT(<<\"right-\", x>>) /\\ x = 0 THEN Nat ELSE {0}\nInv == 0 \\in (Left \\cup Right)",
            &[
                "<<\"left-\", 0>>",
                "<<\"right-\", 0>>",
                "<<\"left-\", 1>>",
                "<<\"right-\", 1>>",
            ][..],
            arms,
        ),
        (
            "a_arm_print",
            "Left == IF PrintT(<<\"left\", x>>) THEN {0} ELSE {1}\nRight == IF x = 0 THEN Nat ELSE {0}\nInv == 0 \\in (Left \\cup Right)",
            &["<<\"left\", 0>>", "<<\"left\", 1>>"],
            arms,
        ),
        (
            "split_left_print_right",
            "R == {PrintT(<<\"r\", x>>)}\nInv == TRUE \\in ((IF x = 0 THEN SUBSET {1} ELSE {TRUE}) \\cup R)",
            &["<<\"r\", 0>>", "<<\"r\", 1>>"],
            Some(evaluation_order::Decline::Identity(LAZY_FORM)),
        ),
    ] {
        let want = pass.printing(prints);
        assert_union_case(what, &spec("x' = 1 - x", body), &want, decline);
    }
}

/// The generator probes whether it can build a lazy operand before it evaluates it, and
/// the probe's register writes and prints are undone: the operand's `TLCSet` runs once, so
/// the register reads 1 (2 distinct, 3 generated), and its print shows once, in an
/// ASSUME, a constant invariant, and a membership in `SUBSET` read through its syntax
#[test]
fn a_probed_operand_runs_its_effects_once() {
    let operand = "SUBSET (IF TLCSet(1, TLCGet(1) + 1) THEN {1} ELSE {})";
    for (what, next, check, want) in [
        (
            "union_operand_eval_twice",
            "x' = 1",
            "ASSUME TLCGet(1) = 1",
            Verdict::Ok(2, 3),
        ),
        (
            "b_assume_assert",
            "x' = 1 - x",
            "ASSUME Assert(TLCGet(1) = 1, \"operand ran twice\")",
            Verdict::Ok(2, 3),
        ),
    ] {
        let body =
            format!("ASSUME TLCSet(1, 0)\nASSUME TRUE \\in (({operand}) \\cup {{TRUE}})\n{check}");
        assert_verdict(what, &spec(next, &body), NO_INV_CFG, &[], want);
    }
    for (what, next, body, cfg, want, line) in [
        (
            "operand_once_print",
            "x' = 1",
            "ASSUME TRUE \\in ((SUBSET (IF Print(\"operand\", TRUE) THEN {1} ELSE {})) \\cup {TRUE})",
            NO_INV_CFG,
            Verdict::Ok(2, 3),
            "\"operand\"  TRUE",
        ),
        (
            "b_const_inv_print",
            "x' = 1 - x",
            "Inv == TRUE \\in ((SUBSET (IF Print(\"op\", TRUE) THEN {1} ELSE {})) \\cup {TRUE})",
            INV_CFG,
            Verdict::Ok(2, 3),
            "\"op\"  TRUE",
        ),
        (
            "probe_set_print",
            "x' = 1 - x",
            "ASSUME {} \\in SUBSET (IF Print(\"op\", TRUE) THEN {1} ELSE {})",
            NO_INV_CFG,
            Verdict::Ok(2, 3),
            "\"op\"  TRUE",
        ),
    ] {
        assert_prints(what, &spec(next, body), cfg, want, &[line]);
    }
}

/// A `Nat` or `Seq` the spec defines, in a LET or at the top, is the listed set it names,
/// which TLC merges with `{1}`, comparing `1` with `"a"`: exit 75. TLC's own `Nat` is lazy,
/// so TLC tests the listed `{"a"}` first and stops comparing `1` with `"a"` too
#[test]
fn a_spec_defined_standard_name_is_not_lazy() {
    let unchanged = |body: &str| {
        format!(
            "---- MODULE M ----\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\n{body}\n====\n"
        )
    };
    let trace = [state_json!({"x": "0"})];
    let want = evaluation_order::Answer::invariant_error(75, "Inv", (1, 1, 1), &trace);
    for (what, tla) in [
        (
            "cup_shadow_pass",
            unchanged("Nat == {\"a\"}\nInv == 1 \\in (Nat \\cup {1})"),
        ),
        (
            "cup_let_shadow_pass",
            unchanged("Inv == LET Nat == {\"a\"} IN 1 \\in (Nat \\cup {1})"),
        ),
        (
            "cup_seq_shadow_pass",
            unchanged("Seq(s) == {\"a\"}\nInv == 1 \\in (Seq({}) \\cup {1})"),
        ),
        (
            "let_seq_shadow",
            spec(
                "x' = 1 - x",
                "Inv == LET Seq(s) == {\"a\"} IN 1 \\in (Seq({}) \\cup {1})",
            ),
        ),
        (
            "standard_nat",
            spec("x' = 1 - x", "Inv == 1 \\in (Nat \\cup {\"a\"})"),
        ),
    ] {
        let decline = (what == "let_seq_shadow").then_some(evaluation_order::Decline::Identity(
            "membership in a set whose lazy TLC form the syntax does not tell",
        ));
        assert_union_case(what, &tla, &want, decline);
    }
}

/// A union operand whose arms TLC holds differently is tested in the arm taken, also
/// under a `\` and beside a lazy operand, and `\subseteq` tests each element against a lazy
/// union as membership does. TLC's verdicts: a pass with 2 distinct and 3 generated states,
/// or an error with its trace
#[test]
fn a_conditional_operand_is_tested_in_the_arm_taken() {
    let one = |body: &str| spec("x' = 1", body);
    let flip = |body: &str| spec("x' = 1 - x", body);
    let start = [state_json!({"x": "0"})];
    let step = [state_json!({"x": "0"}), state_json!({"x": "1"})];
    let pass = evaluation_order::Answer::passed((2, 3, 2));
    let after_step = evaluation_order::Answer::invariant_error(76, "Inv", (2, 2, 2), &step);
    let at_init = evaluation_order::Answer::invariant_error(75, "Inv", (1, 1, 1), &start);
    let mixed = Some(evaluation_order::Decline::Runner(
        "comparison of mixed value kinds depends on TLC's Java class order",
    ));
    let lazy = Some(evaluation_order::Decline::Generation(
        "identity-sensitive: membership in a set whose lazy TLC form the syntax does not tell",
    ));
    let subset = Some(evaluation_order::Decline::Runner(
        "unsupported construct in compiled model",
    ));
    for (what, tla, want, decline) in [
        // the `Nat` arm is tested before `SUBSET {1}` on x = 1, which stops TLC
        (
            "false_guard_nested_lazy",
            one(r"Inv == (x = x) /\ (TRUE \in ((IF x = 0 THEN {TRUE} ELSE Nat) \cup SUBSET {1}))"),
            after_step,
            mixed,
        ),
        (
            "left_arm_under_diff",
            one(
                r"Inv == (x = x) /\ (TRUE \in (((IF x = 0 THEN SUBSET {2} ELSE {FALSE}) \ {}) \cup {TRUE}))",
            ),
            pass,
            mixed,
        ),
        (
            "subset_interval",
            one(r"Inv == (x = x) /\ ({TRUE} \subseteq ((SUBSET {2}) \cup {TRUE}))"),
            pass,
            None,
        ),
        (
            "nested_arms",
            flip(
                r"Inv == 0 \in (((IF x = 0 THEN Nat ELSE {1}) \cup {2}) \cup (IF x = 1 THEN Nat ELSE {3}))",
            ),
            pass,
            lazy,
        ),
        // TLC lists `{FALSE} \ {3}`, comparing FALSE with 3
        (
            "diff_eager_err",
            flip(r"Inv == TRUE \in (((IF x = 0 THEN SUBSET {2} ELSE {FALSE}) \ {3}) \cup {TRUE})"),
            after_step,
            lazy,
        ),
        // a lazy `SUBSET {2} \ {"a"}` asks `{"a"}` about `{2}` only once `SUBSET {2}` holds it
        (
            "diff_lazy_err",
            flip(r#"Inv == {2} \in (((IF x = 0 THEN SUBSET {2} ELSE {{5}}) \ {"a"}) \cup {})"#),
            at_init,
            lazy,
        ),
        (
            "subseteq_runtime",
            flip(r"Inv == {x} \subseteq ((SUBSET {2}) \cup {0, 1})"),
            pass,
            None,
        ),
        (
            "subseteq_runtime_miss",
            flip(r"Inv == {x, 7} \subseteq ((SUBSET {2}) \cup {0, 1})"),
            at_init,
            subset,
        ),
        (
            "subseteq_err",
            flip(r"Inv == {x} \subseteq ((SUBSET {2}) \cup {1})"),
            at_init,
            subset,
        ),
    ] {
        assert_union_case(what, &tla, &want, decline);
    }
}

/// A `\cup` of two sets TLC computes builds one enumeration, which compares the members of
/// both before any test of a member. So `0 \in ({0} \cup {TRUE})` is an error, though the left
/// operand alone holds 0, whatever picked the right operand: a CASE, an operator's argument or
/// a name whose condition prints. With `SUBSET {x}` on the right the union stays lazy, and a
/// test stops in the left operand. A right operand that is no set is never looked at there
#[test]
fn a_member_of_the_left_operand_hides_no_comparison() {
    let flip = |body: &str| spec("x' = 1 - x", body);
    let step = [state_json!({"x": "0"}), state_json!({"x": "1"})];
    let pass = evaluation_order::Answer::passed((2, 3, 2));
    let error = evaluation_order::Answer::invariant_error(76, "Inv", (2, 2, 2), &step);
    let untold = Some(evaluation_order::Decline::Identity(
        "a union TLC may build of sets whose members may not compare",
    ));
    for (what, body, want, decline) in [
        (
            "case_arm",
            r"Inv == 0 \in ({0} \cup (CASE x = 0 -> SUBSET {x} [] OTHER -> {TRUE}))",
            error,
            None,
        ),
        (
            "operator_argument",
            "F(y) == IF y = 0 THEN SUBSET {y} ELSE {TRUE}\nInv == 0 \\in ({0} \\cup F(x))",
            error,
            None,
        ),
        (
            "local_operator",
            "Inv == LET F(y) == IF y = 0 THEN SUBSET {y} ELSE {TRUE} IN 0 \\in ({0} \\cup F(x))",
            error,
            None,
        ),
        (
            "printing_operator",
            "F(y) == IF PrintT(y) /\\ y = 0 THEN SUBSET {y} ELSE {TRUE}\nInv == 0 \\in ({0} \\cup F(x))",
            error.printing(&["0", "1"]),
            None,
        ),
        (
            "printing_name",
            r"Inv == 0 \in ({0} \cup (LET L == IF x = 0 THEN (IF PrintT(x) THEN {1} ELSE SUBSET {x}) ELSE {TRUE} IN L))",
            error.printing(&["0"]),
            None,
        ),
        (
            "printing_condition_over_case",
            r"Inv == 0 \in ({0} \cup (IF PrintT(x) THEN (CASE x = 0 -> SUBSET {x} [] OTHER -> {TRUE}) ELSE {2}))",
            error.printing(&["0", "1"]),
            None,
        ),
        (
            "case_guards_in_order",
            r"Inv == 0 \in ({0} \cup (CASE PrintT(3) /\ x = 1 -> SUBSET {x} [] PrintT(4) -> {1}))",
            pass.printing(&["3", "4", "3"]),
            None,
        ),
        (
            "record_field",
            r"Inv == 0 \in ({0} \cup [a |-> IF x = 0 THEN SUBSET {x} ELSE {TRUE}].a)",
            error,
            untold,
        ),
        (
            "function_result",
            r"Inv == 0 \in ({0} \cup [i \in 0..1 |-> IF i = 0 THEN SUBSET {x} ELSE {TRUE}][x])",
            error,
            untold,
        ),
        (
            "no_set",
            r"Inv == 0 \in ({0} \cup (IF x = 0 THEN {1} ELSE 5))",
            pass,
            None,
        ),
        // startup evaluates the name once and keeps its enumeration, which a later use counts
        (
            "kept_print",
            "D == {Print(\"kept\", 0)}\nInv == 0 \\in (D \\cup (IF x = 0 THEN {1} ELSE {2}))",
            pass.printing(&["\"kept\"  0"]),
            None,
        ),
        (
            "kept_print_error",
            "D == {Print(\"kept\", 0)}\nInv == 0 \\in (D \\cup (IF x = 0 THEN SUBSET {x} ELSE {TRUE}))",
            error.printing(&["\"kept\"  0"]),
            None,
        ),
    ] {
        assert_union_case(what, &flip(body), &want, decline);
    }
}

/// TLC builds the union below wherever it stands, and raises on comparing `0` with `TRUE` as it
/// does (exit 76), so a test that finds its member in the left operand must not pass. A
/// compiled search asked for by name may decline the forms it holds lazily around the union
#[test]
fn a_nested_union_hides_no_comparison() {
    let flip = |body: &str| {
        spec("x' = 1 - x", body).replace("EXTENDS Naturals", "EXTENDS Naturals, Sequences")
    };
    let step = [state_json!({"x": "0"}), state_json!({"x": "1"})];
    let pass = evaluation_order::Answer::passed((2, 3, 2));
    let error = evaluation_order::Answer::invariant_error(76, "Inv", (2, 2, 2), &step);
    let untold = Some(evaluation_order::Decline::Identity(
        "a union TLC may build of sets whose members may not compare",
    ));
    for (what, test, want, decline) in [
        ("subset", r"{0} \subseteq ({0} \cup F(x))", error, None),
        ("empty_subset", r"{} \subseteq ({0} \cup F(x))", error, None),
        (
            "conditional_subset",
            r"{0} \subseteq ({0} \cup (IF x = 0 THEN SUBSET {x} ELSE {TRUE}))",
            error,
            None,
        ),
        (
            "case_subset",
            r"{0} \subseteq ({0} \cup (CASE x = 0 -> SUBSET {x} [] OTHER -> {TRUE}))",
            error,
            None,
        ),
        (
            "printing_subset",
            r"{0} \subseteq ({0} \cup (IF PrintT(x) /\ x = 0 THEN SUBSET {x} ELSE {2}))",
            pass.printing(&["0", "1"]),
            None,
        ),
        (
            "third_operand",
            r"0 \in (({0} \cup F(x)) \cup {5})",
            error,
            None,
        ),
        ("powerset", r"{0} \in SUBSET ({0} \cup F(x))", error, untold),
        ("sequences", r"<<0>> \in Seq({0} \cup F(x))", error, untold),
        (
            "functions",
            r"[i \in {1} |-> 0] \in [{1} -> {0} \cup F(x)]",
            error,
            untold,
        ),
        (
            "records",
            r"[a |-> 0] \in [a : {0} \cup F(x)]",
            error,
            untold,
        ),
    ] {
        let body = format!("F(y) == IF y = 0 THEN SUBSET {{y}} ELSE {{TRUE}}\nInv == {test}");
        assert_union_case(what, &flip(&body), &want, decline);
    }
}

/// `\cap` of a conditional TLC holds differently in its arms is refused, as TLC compares
/// each member of the listed arm with the other operand's, which the generator does not
/// model there: TLC stops on `FALSE \in SUBSET {3}` (exit 76), as tier 0 does past the refusal
#[test]
fn a_conditional_under_cap_is_refused() {
    let tla = spec(
        "x' = 1",
        r"Inv == (x = x) /\ (TRUE \in (((IF x = 0 THEN SUBSET {2} ELSE {FALSE}) \cap SUBSET {3}) \cup {TRUE}))",
    );
    assert_verdict_past(
        "left_arm_under_cap",
        &tla,
        INV_CFG,
        &[],
        Verdict::Refused,
        Verdict::ErrorTrace(76, "x", &["0", "1"]),
    );
}

#[test]
fn assignment_enumeration_flattens_only_enumerated_sets() {
    let dir = tempfile::tempdir().unwrap();
    let union_order = Some(evaluation_order::Decline::Identity(
        "an assignment from a UNION whose order the syntax does not tell",
    ));
    let lazy_union = Some(evaluation_order::Decline::Identity(
        "an assignment from a union TLC may or may not keep lazily, which decides whether it enumerates repeats",
    ));
    for (set, generated, decline) in [
        ("UNION {0..1, 1..2}", 13, union_order),
        ("UNION {{0,1}, 1..2}", 13, union_order),
        ("UNION {A, B}", 10, None),
        (r"(UNION {{0,1},{1,2}}) \cup {1}", 10, None),
        (r"(UNION {A, B}) \cup {1}", 10, None),
        (r"(UNION {{0,1}, 1..2}) \cup {1}", 16, lazy_union),
        ("U(1)", 13, union_order),
    ] {
        let tla = format!(
            "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE x\nA == {{0,1}}\nB == {{1,2}}\nU(k) == UNION {{0..k,k..2}}\nInit == x = 0\nNext == x' \\in {set}\n====\n"
        );
        let (tla, cfg) = write_spec(dir.path(), "M", &tla, "INIT Init\nNEXT Next\n");
        for backend in BACKENDS.into_iter().chain(["interp"]) {
            let (code, v) = crate::support::check(&tla, &cfg, backend, &[]);
            if let Some(why) = decline.filter(|_| forces_compiled(backend) && code == Some(1)) {
                assert_declined(&format!("{set} {backend}"), code, &v, why);
                continue;
            }
            assert_eq!(code, Some(0), "{set} {backend}: {v}");
            assert_eq!(v["result"], "ok", "{set} {backend}: {v}");
            assert_eq!(counts(&v), (3, generated, 2), "{set} {backend}: {v}");
            assert!(v["trace"].is_null(), "{set} {backend}: {v}");
        }
    }
}

#[test]
fn assignment_enumeration_conditional_keeps_the_selected_walk() {
    let dir = tempfile::tempdir().unwrap();
    let tla = spec(r"x' \in (IF x = 0 THEN UNION {0..1, 1..2} ELSE {0})", "");
    let (tla, cfg) = write_spec(dir.path(), "M", &tla, NO_INV_CFG);
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        let (code, v) = crate::support::check(&tla, &cfg, backend, &[]);
        if matches!(backend, "jit" | "rustc") {
            assert_eq!(code, Some(1), "{backend}: {v}");
            assert_eq!(v["result"], "stopped", "{backend}: {v}");
            assert_eq!(v["error"]["kind"], "generation", "{backend}: {v}");
            assert_eq!(v["error"]["reason"], "unsupported", "{backend}: {v}");
            assert!(v["stats"].is_null(), "{backend}: {v}");
        } else {
            assert_eq!(code, Some(0), "{backend}: {v}");
            assert_eq!(v["result"], "ok", "{backend}: {v}");
            assert_eq!(counts(&v), (3, 7, 2), "{backend}: {v}");
        }
        assert!(v["trace"].is_null(), "{backend}: {v}");
    }
}
