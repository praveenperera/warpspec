//! An Init that ranges over a filter of a large record set, as `can \in {c \in Can : P(c)}`
//! does over the 9,006,001 cans of `CoffeeCan3000Beans`. The generator keeps the members the
//! filter keeps as one Init branch, filtered once, where it used to walk the record set again
//! for each enumeration of Init and fork a branch per member. Its initial states must still be
//! TLC's, in TLC's order: the counts of a passing check, with or without a CONSTRAINT, the
//! first initial state an invariant fails on, and, where the predicate raises an error on a
//! later member, the invariant TLC reports on an earlier initial state or else TLC's error
//! evaluating Init
//!
//! Each verdict is TLC 2026.12.01's (`-workers 1`)

use std::path::Path;

use serde_json::{Value, json};

use crate::evaluation_order::{
    Answer, Decline, assert_answer, assert_verdict_declined, forces_compiled,
};
use crate::harness::{counts, json, run};
use crate::support::{BACKENDS, arg, check_modes, write_spec};

/// 301 * 301 cans, of which the 45,150 holding 1 to 300 beans are initial states
const FILTERED_INIT_TLA: &str = "---- MODULE FilteredInit ----
EXTENDS Naturals
CONSTANT N
VARIABLE can
Can == [black : 0..N, white : 0..N]
Init == can \\in {c \\in Can : c.black + c.white \\in 1..N}
Count == can.black + can.white
Next == \\/ /\\ Count > 1 /\\ can.black >= 1 /\\ can' = [can EXCEPT !.black = @ - 1]
        \\/ /\\ Count > 1 /\\ can.white >= 2 /\\ can' = [can EXCEPT !.black = @ + 1, !.white = @ - 2]
        \\/ /\\ Count = 1 /\\ UNCHANGED can
TypeOK == can \\in Can
Small == Count < 5
Keep == can.black # 1
====
";

/// The filter keeps `white < 3` until the first can with 2 black beans, where its predicate
/// divides by zero
const FILTERED_INIT_ERROR_TLA: &str = "---- MODULE FilteredInitError ----
EXTENDS Naturals
CONSTANT N
VARIABLE can
Can == [black : 0..N, white : 0..N]
Init == can \\in {c \\in Can : IF c.black = 2 THEN 1 \\div (c.white - c.white) = 0 ELSE c.white < 3}
Next == UNCHANGED can
Inv == can.white # 1
====
";

/// The storage modes a check runs in: exact, `--compact` with room for every state, and
/// `--spill`, spilling everything past its first flush
fn storage(spill: &str) -> [Vec<&str>; 3] {
    [
        vec![],
        vec!["--compact", "2^14", "--skip-liveness"],
        vec![
            "--compact",
            "16",
            "--slots",
            "64",
            "--spill",
            spill,
            "--spill-ram",
            "0",
            "--skip-liveness",
        ],
    ]
}

/// The exit code and report of `warpspec check --json` on one worker under `backend` with
/// `extra`, from an empty spill directory
fn check(
    dir: &Path,
    (name, tla): (&str, &str),
    cfg: &str,
    backend: &str,
    extra: &[&str],
) -> (Option<i32>, Value) {
    let (spec, conf) = write_spec(dir, name, tla, cfg);
    let _ = std::fs::remove_dir_all(dir.join("spill"));
    let mut args = vec![
        "check",
        arg(&spec),
        arg(&conf),
        "--cpu",
        "--cpu-backend",
        backend,
        "--threads",
        "1",
        "--json",
    ];
    args.extend_from_slice(extra);
    let out = run(&args);
    (out.status.code(), json(&out))
}

/// Each state's `can` along the report's trace
fn trace_cans(v: &Value) -> Vec<Value> {
    v["trace"]
        .as_array()
        .map(|t| t.iter().map(|s| s["vars"]["can"].clone()).collect())
        .unwrap_or_default()
}

#[test]
fn a_filtered_record_set_init_counts_what_tlc_counts() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let spill = dir.path().join("spill");
    for (cfg, want, bounded) in [
        // TLC: 45,450 distinct of 135,451 generated, depth 1
        (
            "CONSTANT N = 300\nINIT Init\nNEXT Next\nINVARIANT TypeOK\n",
            (45_450, 135_451, 1),
            false,
        ),
        // TLC: 45,150 distinct of 134,853 generated, depth 1, the CONSTRAINT pruning the
        // successors with one black bean
        (
            "CONSTANT N = 300\nINIT Init\nNEXT Next\nINVARIANT TypeOK\nCONSTRAINT Keep\n",
            (45_150, 134_853, 1),
            true,
        ),
    ] {
        for backend in BACKENDS {
            for mode in storage(arg(&spill)) {
                let at = format!("{backend} {mode:?} {cfg:?}");
                let (code, v) = check(
                    dir.path(),
                    ("FilteredInit", FILTERED_INIT_TLA),
                    cfg,
                    backend,
                    &mode,
                );
                if bounded && (forces_compiled(backend) || !mode.is_empty()) {
                    assert_eq!(v["result"], "stopped", "{at}: {v}");
                    assert_eq!(v["error"]["kind"], "capacity", "{at}: {v}");
                    assert_eq!(
                        v["error"]["message"], "an assignment's members of 45450 is too large",
                        "{at}: {v}"
                    );
                    for part in ["stats", "compiled_bfs", "stopped_bfs", "violation", "trace"] {
                        assert!(v[part].is_null(), "{at}: {part}: {v}");
                    }
                } else {
                    assert_eq!(code, Some(0), "{at}: {v}");
                    assert_eq!(v["result"], "ok", "{at}: {v}");
                    assert_eq!(v["violation"], Value::Null, "{at}: {v}");
                    assert_eq!(counts(&v), want, "{at}: {v}");
                    assert!(v["trace"].is_null(), "{at}: {v}");
                }
            }
        }
    }
}

#[test]
fn a_filtered_record_set_init_fails_on_the_first_state_tlc_lists() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let spill = dir.path().join("spill");
    for backend in BACKENDS {
        for mode in storage(arg(&spill)) {
            let at = format!("{backend} {mode:?}");
            let (code, v) = check(
                dir.path(),
                ("FilteredInit", FILTERED_INIT_TLA),
                "CONSTANT N = 300\nINIT Init\nNEXT Next\nINVARIANT TypeOK Small\n",
                backend,
                &mode,
            );
            // TLC: Small is violated by the initial state [black |-> 0, white |-> 5]
            assert_eq!(code, Some(12), "{at}: {v}");
            assert_eq!(v["violation"], json!({"property": "Small"}), "{at}: {v}");
            assert_eq!(
                trace_cans(&v),
                [json!({"black": 0, "white": 5})],
                "{at}: {v}"
            );
        }
    }
}

#[test]
fn a_filter_predicate_error_on_a_later_member_stops_where_tlc_stops() {
    let dir = tempfile::tempdir().expect("a temp dir");
    for (cfg, check_inv) in [
        (
            "CONSTANT N = 300\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
            true,
        ),
        (
            "CONSTANT N = 300\nINIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
            false,
        ),
    ] {
        for backend in BACKENDS.into_iter().chain(["interp"]) {
            let (code, v) = check(
                dir.path(),
                ("FilteredInitError", FILTERED_INIT_ERROR_TLA),
                cfg,
                backend,
                &[],
            );
            let at = format!("{backend} {cfg:?}");
            if check_inv {
                // TLC checks Inv before the filter visits the member that raises the error.
                assert_eq!(code, Some(12), "{at}: {v}");
                assert_eq!(v["violation"], json!({"property": "Inv"}), "{at}: {v}");
                assert_eq!(
                    trace_cans(&v),
                    [json!({"black": 0, "white": 1})],
                    "{at}: {v}"
                );
                for totals in ["stats", "compiled_bfs", "stopped_bfs"] {
                    assert!(v[totals].is_null(), "{at}: {totals}: {v}");
                }
            } else {
                assert_eq!(code, Some(75), "{at}: {v}");
                assert_eq!(v["error"]["kind"], "init_evaluation", "{at}: {v}");
                assert_eq!(counts(&v), (6, 6, 1), "{at}: {v}");
                assert!(v["trace"].is_null(), "{at}: {v}");
            }
        }
    }
}

const DIV: &str = r"The second argument of \div is 0.";
const HEAD: &str = "Attempted to apply Head to the empty sequence.";

/// TLC's answer to an Init whose filter's test fails on a member
enum Stops {
    /// Exit 75 with this error, once the members before it made these distinct and generated
    /// states to this depth
    Fails(&'static str, (u64, u64, u64)),
    /// Exit 12 for `Inv` on the state where `s` has this value
    Violates(&'static str),
}

/// A module whose Init and Next are `init` and `next`, where `Div` and `Hd` fail with two
/// different errors
fn failing_spec(init: &str, next: &str, inv: &str) -> String {
    format!(
        "---- MODULE M ----\nEXTENDS Integers, Sequences\nCONSTANTS A, B, C\nVARIABLES s, n\n\
         Div == 1 \\div 0 = 1\nHd == Head(<<>>) = 1\n\
         Good == {{E \\in SUBSET (1..3) : E # {{3}} \\/ Div}}\n\
         Init == {init}\nNext == {next}\nAct == {next}\nInv == {inv}\n====\n"
    )
}

/// The model values are named against the order of their constants
const FAILING_CFG: &str =
    "CONSTANTS A = mz B = mm C = ma\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

/// Asserts every backend and storage mode gives `want`, and `message` where it is an error
fn assert_failing(tla: &str, message: Option<&str>, want: &Answer) {
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        for (at, (code, v)) in check_modes(tla, FAILING_CFG, &[], backend) {
            assert_answer(&at, code, &v, want);
            assert_eq!(v["error"]["message"].as_str(), message, "{at}: {v}");
        }
    }
}

fn stops((init, inv, want): (&str, &str, Stops)) {
    let tla = failing_spec(init, "UNCHANGED <<s, n>>", inv);
    match want {
        Stops::Fails(message, counts) => assert_failing(
            &tla,
            Some(message),
            &Answer::error(75, "init_evaluation", counts, &[]),
        ),
        Stops::Violates(s) => assert_failing(
            &tla,
            None,
            &Answer::violated_initially("Inv", &[json!({"n": "0", "s": s})]),
        ),
    }
}

crate::support::case_tests! {
    /// TLC tests a member of a lazy set as it reaches it, so the members before the one that
    /// fails are states, whose invariants it has checked
    a_failing_member_ends_init_where_tlc_reaches_it, stops;
    first => (
        r"n = 0 /\ s \in {E \in SUBSET (1..3) : E # {} \/ Div}",
        "TRUE",
        Stops::Fails(DIV, (0, 0, 0)),
    ),
    middle => (
        r"n = 0 /\ s \in {E \in SUBSET (1..3) : E # {3} \/ Div}",
        "TRUE",
        Stops::Fails(DIV, (3, 3, 1)),
    ),
    last => (
        r"n = 0 /\ s \in {E \in SUBSET (1..3) : E # 1..3 \/ Div}",
        "TRUE",
        Stops::Fails(DIV, (7, 7, 1)),
    ),
    only => (
        r"n = 0 /\ s \in {E \in SUBSET {} : Div}",
        "TRUE",
        Stops::Fails(DIV, (0, 0, 0)),
    ),
    after_a_violation => (
        r"n = 0 /\ s \in {E \in SUBSET (1..3) : E # {3} \/ Div}",
        "s # {2}",
        Stops::Violates("{2}"),
    ),
    before_a_violation => (
        r"n = 0 /\ s \in {E \in SUBSET (1..3) : E # {3} \/ Div}",
        "s # {1, 2}",
        Stops::Fails(DIV, (3, 3, 1)),
    ),
    first_before_a_violation => (
        r"n = 0 /\ s \in {E \in SUBSET (1..3) : E # {} \/ Div}",
        "s # {1}",
        Stops::Fails(DIV, (0, 0, 0)),
    ),
    two_errors => (
        r"n = 0 /\ s \in {E \in SUBSET (1..3) : IF E = {2} THEN Hd ELSE E # {1, 2} \/ Div}",
        "TRUE",
        Stops::Fails(HEAD, (2, 2, 1)),
    ),
    two_errors_swapped => (
        r"n = 0 /\ s \in {E \in SUBSET (1..3) : IF E = {2} THEN Div ELSE E # {1, 2} \/ Hd}",
        "TRUE",
        Stops::Fails(DIV, (2, 2, 1)),
    ),
    before_a_later_conjunct_fails => (
        r"n = 0 /\ s \in {E \in SUBSET (1..3) : E # {3} \/ Div} /\ (s # {2} \/ Hd)",
        "TRUE",
        Stops::Fails(HEAD, (2, 2, 1)),
    ),
    not_boolean => (
        r"n = 0 /\ s \in {E \in SUBSET (1..3) : IF E = {2} THEN 7 ELSE TRUE}",
        "TRUE",
        Stops::Fails("A non-boolean expression (integer 7) was used as a formula", (2, 2, 1)),
    ),
}

crate::support::case_tests! {
    /// One filter inside another tests each member in turn, and each member of an outer
    /// variable's filter walks the inner variable's filter before the next is tested
    failing_filters_interleave_as_tlc_does, stops;
    nested_inner_fails_first => (
        r"n = 0 /\ s \in {E \in {D \in SUBSET (1..3) : D # {2} \/ Hd} : E # {3} \/ Div}",
        "TRUE",
        Stops::Fails(HEAD, (2, 2, 1)),
    ),
    nested_outer_fails_first => (
        r"n = 0 /\ s \in {E \in {D \in SUBSET (1..3) : D # {3} \/ Hd} : E # {2} \/ Div}",
        "TRUE",
        Stops::Fails(DIV, (2, 2, 1)),
    ),
    inner_variable_fails_first => (
        r"n \in {E \in SUBSET {1, 2} : E # {2} \/ Hd} /\ s \in {E \in SUBSET {1, 2} : E # {1} \/ Div}",
        "TRUE",
        Stops::Fails(DIV, (1, 1, 1)),
    ),
    inner_variable_fails_on_a_later_walk => (
        r"n \in {E \in SUBSET {1, 2} : E # {2} \/ Hd} /\ s \in {E \in SUBSET {1, 2} : E # {1, 2} \/ n = {} \/ Div}",
        "TRUE",
        Stops::Fails(DIV, (7, 7, 1)),
    ),
    outer_variable_fails => (
        r"n \in {E \in SUBSET {1, 2} : E # {2} \/ Hd} /\ s \in {E \in SUBSET {1, 2} : E # {1}}",
        "TRUE",
        Stops::Fails(HEAD, (6, 6, 1)),
    ),
    fails_for_one_of_many_outer_members => (
        r"n \in 1..300 /\ s \in {E \in SUBSET (1..3) : E # {3} \/ 1 \div (n - 7) < 2}",
        "TRUE",
        Stops::Fails(DIV, (51, 51, 1)),
    ),
}

crate::support::case_tests! {
    /// Two members fail with different errors, so the one reported shows which TLC reaches
    /// first. It ranks record fields as it first meets their names, lists a smaller subset
    /// before a larger one, and puts the reduced side of a union first
    the_first_failing_member_follows_tlc_order, stops;
    tuples => (
        r#"n = 0 /\ s \in {p \in (1..3) \X {"b", "a"} : IF p = <<2, "a">> THEN Hd ELSE p # <<2, "b">> \/ Div}"#,
        "TRUE",
        Stops::Fails(HEAD, (2, 2, 1)),
    ),
    tuples_of_sets => (
        r"n = 0 /\ s \in {p \in {{2}, {1, 3}} \X {2, 1} : IF p = <<{1, 3}, 1>> THEN Hd ELSE p # <<{2}, 2>> \/ Div}",
        "TRUE",
        Stops::Fails(DIV, (1, 1, 1)),
    ),
    tuple_bound => (
        r"n = 0 /\ s \in {<<a, b>> \in (0..2) \X (0..2) : a \div (b - 1) < 2}",
        "TRUE",
        Stops::Fails(DIV, (1, 1, 1)),
    ),
    tuple_bound_too_narrow => (
        r"n = 0 /\ s \in {<<a, b>> \in (0..2) \X (0..2) \X {1} : a < 2}",
        "TRUE",
        Stops::Fails("Attempted to bind a tuple of 2 names to <<0, 0, 1>>", (0, 0, 0)),
    ),
    records => (
        r"n = 0 /\ s \in {r \in [zz : 1..2, aa : 1..2] : IF r = [aa |-> 1, zz |-> 2] THEN Hd ELSE r # [aa |-> 2, zz |-> 1] \/ Div}",
        "TRUE",
        Stops::Fails(DIV, (1, 1, 1)),
    ),
    functions => (
        r#"n = 0 /\ s \in {f \in [{"y", "x"} -> 1..2] : IF f = [x |-> 1, y |-> 2] THEN Hd ELSE f # [x |-> 2, y |-> 1] \/ Div}"#,
        "TRUE",
        Stops::Fails(HEAD, (1, 1, 1)),
    ),
    subsets_by_size => (
        r"n = 0 /\ s \in {E \in SUBSET (1..3) : IF E = {3} THEN Hd ELSE E # {1, 2} \/ Div}",
        "TRUE",
        Stops::Fails(HEAD, (3, 3, 1)),
    ),
    subsets_of_strings => (
        r#"n = 0 /\ s \in {E \in SUBSET {"b", "a"} : IF E = {"a"} THEN Hd ELSE E # {"b"} \/ Div}"#,
        "TRUE",
        Stops::Fails(HEAD, (1, 1, 1)),
    ),
    subsets_of_model_values => (
        r"n = 0 /\ s \in {E \in SUBSET {C, A, B} : IF E = {A} THEN Hd ELSE E # {C} \/ Div}",
        "TRUE",
        Stops::Fails(HEAD, (1, 1, 1)),
    ),
    pairs_of_model_values => (
        r"n = 0 /\ s \in {p \in {C, A} \X {B, A} : IF p = <<A, A>> THEN Hd ELSE p # <<C, B>> \/ Div}",
        "TRUE",
        Stops::Fails(HEAD, (0, 0, 0)),
    ),
    union_as_written => (
        r"n = 0 /\ s \in {E \in (SUBSET {3}) \cup (SUBSET {1, 2}) : IF E = {1} THEN Hd ELSE E # {3} \/ Div}",
        "TRUE",
        Stops::Fails(DIV, (1, 1, 1)),
    ),
    union_repeating_members => (
        r"n = 0 /\ s \in {E \in (SUBSET {3}) \cup (SUBSET {1, 2}) : E # {1, 2} \/ Div}",
        "TRUE",
        Stops::Fails(DIV, (4, 5, 1)),
    ),
    union_with_a_reduced_side => (
        r"n = 0 /\ s \in {E \in (SUBSET {1, 2}) \cup {{3}} : IF E = {1} THEN Hd ELSE E # {3} \/ Div}",
        "TRUE",
        Stops::Fails(DIV, (0, 0, 0)),
    ),
    union_of_filters => (
        r"n = 0 /\ s \in {E \in SUBSET (1..3) : E # {2} \/ Hd} \cup {E \in SUBSET (1..3) : Div}",
        "TRUE",
        Stops::Fails(HEAD, (2, 2, 1)),
    ),
    union_beside_a_list => (
        r"n = 0 /\ s \in Good \cup {{1, 2}, {3}}",
        "TRUE",
        Stops::Fails(DIV, (5, 5, 1)),
    ),
    reduced_set => (
        r"n = 0 /\ s \in {k \in 1..3 : IF k = 3 THEN Div ELSE k # 2 \/ Hd}",
        "TRUE",
        Stops::Fails(HEAD, (0, 0, 0)),
    ),
    large_reduced_set => (
        r"n = 0 /\ s \in {k \in (1..3000) \cup (5000..7000) : IF k = 5040 THEN Hd ELSE 1 \div (k - 6000) < 0}",
        "TRUE",
        Stops::Fails(HEAD, (0, 0, 0)),
    ),
}

crate::support::case_tests! {
    /// A definition or a taken `IF` arm hands Init the lazy set itself, while TLC lists every
    /// domain of a quantifier before it binds one, so a test that fails there leaves no state
    a_failing_filter_reached_through_another_form, stops;
    defined => (r"n = 0 /\ s \in Good", "TRUE", Stops::Fails(DIV, (3, 3, 1))),
    taken_arm => (
        r"n = 0 /\ s \in IF n = 0 THEN Good ELSE SUBSET {1}",
        "TRUE",
        Stops::Fails(DIV, (3, 3, 1)),
    ),
    exists => (r"n = 0 /\ \E E \in Good : s = E", "TRUE", Stops::Fails(DIV, (0, 0, 0))),
    exists_beside_a_bound => (
        r"\E k \in 1..2, E \in Good : s = E /\ n = k",
        "TRUE",
        Stops::Fails(DIV, (0, 0, 0)),
    ),
    exists_beside_an_empty_bound => (
        r"n = 0 /\ \E k \in {}, E \in Good : s = E",
        "TRUE",
        Stops::Fails(DIV, (0, 0, 0)),
    ),
    forall => (r"n = 0 /\ \A E \in Good : s = E", "TRUE", Stops::Fails(DIV, (0, 0, 0))),
}

/// A successor's filter tests its members in the same order, and ENABLED stops at the first
/// that passes
#[test]
fn a_failing_filter_in_next_follows_tlc_order() {
    let init = r"n = 0 /\ s = {}";
    let tla = failing_spec(init, r"n' = n /\ s' \in Good", "TRUE");
    let initial = [json!({"n": "0", "s": "{}"})];
    let want = Answer::error(255, "next_evaluation", (3, 4, 2), &initial);
    assert_failing(&tla, Some(DIV), &want);

    let passes = failing_spec(init, r"n' = n /\ s' \in Good", "TRUE").replace(
        "\nNext == n' = n /\\ s' \\in Good\n",
        "\nNext == ENABLED Act /\\ UNCHANGED <<s, n>>\n",
    );
    assert_failing(&passes, None, &Answer::passed((1, 2, 1)));
}

/// TLC lists the quantifier's domain and stops with exit 75 before any state. The compiled
/// search evaluates a quantifier that assigns nothing as a value, whose walk of a lazy set has
/// no proven order
#[test]
fn a_quantified_guard_over_a_failing_filter_is_left_to_the_interpreter() {
    assert_verdict_declined(
        "forall guard",
        &failing_spec(
            r"n = 0 /\ s = {} /\ \A E \in Good : s # E",
            "UNCHANGED <<s, n>>",
            "TRUE",
        ),
        FAILING_CFG,
        Decline::MemberOrder,
        Answer::error(75, "init_evaluation", (0, 0, 0), &[]),
    );
}
