//! Operators on a value whose kind is known only while the check runs. An operator that needs a
//! Boolean, a set, a sequence, a record or a function once refused to compile where the static
//! sort was not exactly the one it expected, so a forced compiled search, and every `--compact`
//! or `--spill` one, stopped without an answer. Each answer here is TLC's (tla2tools.jar,
//! `-workers 1`): its exit, totals and trace

use std::path::Path;

use serde_json::Value;

use crate::evaluation_order::{Answer, assert_answer};
use crate::gen_error_class::check_every_mode;
use crate::harness::AUTO_COLD;
use crate::support::{check, check_modes, write_spec};

/// A module's body and the lines of its cfg past INIT, NEXT and CHECK_DEADLOCK
struct Case {
    body: &'static str,
    cfg: &'static str,
    want: Want,
}

/// How TLC ends, with its distinct states, generated states and depth
enum Want {
    Passes((u64, u64, u64)),
    /// Exit 12 for the invariant, each state of the trace by what TLC prints for its variables
    Violates(&'static str, (u64, u64, u64), &'static [&'static str]),
    /// An error evaluating the invariant
    Fails(i32, &'static str, (u64, u64, u64), &'static [&'static str]),
    /// An error computing the initial states or a successor, by the report's kind
    Stops(i32, &'static str, (u64, u64, u64), &'static [&'static str]),
}

/// Requires TLC's whole answer on the interpreter, the default backend and the JIT under every
/// storage
fn agrees(case: Case) {
    agrees_on(case, |dir, tla, cfg, assert_case| {
        for backend in ["interp", AUTO_COLD] {
            let (spec, conf) = write_spec(dir, "M", tla, cfg);
            let (code, v) = check(&spec, &conf, backend, &[]);
            assert_case(backend, code, &v);
        }
        for (at, (code, v)) in check_modes(tla, cfg, &[], "jit") {
            // a table of fingerprints alone refuses a VIEW
            if at.ends_with("exact") || !cfg.contains("VIEW") {
                assert_case(&format!("jit {at}"), code, &v);
            }
        }
    });
}

/// Requires it of the interpreter and the default backend
fn agrees_by_default(case: Case) {
    agrees_on(case, |dir, tla, cfg, assert_case| {
        for backend in ["interp", AUTO_COLD] {
            let (spec, conf) = write_spec(dir, "M", tla, cfg);
            let (code, v) = check(&spec, &conf, backend, &[]);
            assert_case(backend, code, &v);
        }
    });
}

/// Requires it of the interpreter and the default backend. The JIT may refuse the case, but never
/// claims an error that TLC does not raise, which would stop the default too
fn agrees_or_refuses(case: Case) {
    agrees_on(case, |dir, tla, cfg, assert_case| {
        for backend in ["interp", AUTO_COLD] {
            let (spec, conf) = write_spec(dir, "M", tla, cfg);
            let (code, v) = check(&spec, &conf, backend, &[]);
            assert_case(backend, code, &v);
        }
        for (at, (code, v)) in check_modes(tla, cfg, &[], "jit") {
            if v["result"] == "stopped" {
                assert_ne!(v["error"]["reason"], "fault", "jit {at}: {v}");
            } else {
                assert_case(&format!("jit {at}"), code, &v);
            }
        }
    });
}

/// Requires it of both compiled backends too, which takes a compile by `rustc` for each storage
fn agrees_everywhere(case: Case) {
    agrees_on(case, |dir, tla, cfg, assert_case| {
        check_every_mode(dir, "M", tla, cfg, assert_case);
    });
}

type Assert<'a> = &'a mut dyn FnMut(&str, Option<i32>, &Value);

fn agrees_on(case: Case, run: impl FnOnce(&Path, &str, &str, Assert<'_>)) {
    let states = |trace: &[&str]| -> Vec<Value> {
        (trace.iter())
            .map(|s| serde_json::from_str(s).expect("a state"))
            .collect()
    };
    let (trace, want);
    let want = match case.want {
        Want::Passes(totals) => Answer::passed(totals),
        Want::Violates(name, totals, steps) => {
            trace = states(steps);
            want = Answer::violated(name, totals, &trace);
            want
        }
        Want::Fails(exit, name, totals, steps) => {
            trace = states(steps);
            want = Answer::invariant_error(exit, name, totals, &trace);
            want
        }
        Want::Stops(exit, kind, totals, steps) => {
            trace = states(steps);
            want = Answer::error(exit, kind, totals, &trace);
            want
        }
    };
    let extends = match case.body.starts_with("EXTENDS") {
        true => "",
        false => "EXTENDS Integers, Sequences, FiniteSets, TLC\n",
    };
    let tla = format!("---- MODULE M ----\n{extends}{}\n====\n", case.body);
    let cfg = format!("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n{}\n", case.cfg);
    let dir = tempfile::tempdir().expect("temp dir");
    run(dir.path(), &tla, &cfg, &mut |at, code, v| {
        assert_answer(at, code, v, &want);
    });
}

crate::support::case_tests! {
    /// TLC tests the value an invariant gave, and fails on one that is no Boolean
    an_invariant_that_is_no_boolean, agrees;
    one_arm => Case {
        body: r#"VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == IF x = 2 THEN 5 ELSE TRUE"#,
        cfg: "INVARIANT Inv",
        want: Want::Fails(76, "Inv", (3, 3, 3), &[r#"{"x":"0"}"#, r#"{"x":"1"}"#, r#"{"x":"2"}"#]),
    },
    always => Case {
        body: r#"VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == x + 1"#,
        cfg: "INVARIANT Inv",
        want: Want::Fails(75, "Inv", (1, 1, 1), &[r#"{"x":"0"}"#]),
    },
    a_set => Case {
        body: r#"VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == IF x = 1 THEN {} ELSE x < 9"#,
        cfg: "INVARIANT Inv",
        want: Want::Fails(76, "Inv", (2, 2, 2), &[r#"{"x":"0"}"#, r#"{"x":"1"}"#]),
    },
    later_invariant => Case {
        body: r#"VARIABLE x
Init == x = TRUE
Next == x' = FALSE \/ x' = 3
A == TRUE
Inv == x = x /\ A
B == x"#,
        cfg: "INVARIANTS A Inv B",
        want: Want::Violates("B", (2, 2, 2), &[r#"{"x":"TRUE"}"#, r#"{"x":"FALSE"}"#]),
    },
    state_part => Case {
        body: r#"VARIABLE x
Init == x = <<TRUE>>
Next == x' \in {<<3>>, <<TRUE, 1>>}
Inv == x[1]"#,
        cfg: "INVARIANT Inv",
        want: Want::Fails(76, "Inv", (3, 2, 2), &[r#"{"x":"<<TRUE>>"}"#, r#"{"x":"<<3>>"}"#]),
    },
    first_conjunct => Case {
        body: r#"VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == (IF x = 1 THEN 7 ELSE TRUE) /\ (x < 2)"#,
        cfg: "INVARIANT Inv",
        want: Want::Fails(76, "Inv", (2, 2, 2), &[r#"{"x":"0"}"#, r#"{"x":"1"}"#]),
    },
    symmetry => Case {
        body: r#"CONSTANT P
VARIABLE x
Init == x \in [P -> {0}]
Next == \E p \in P: x' = [x EXCEPT ![p] = 1]
S == Permutations(P)
Inv == IF \A p \in P : x[p] = 1 THEN x ELSE TRUE"#,
        cfg: "CONSTANT P = {a, b}\nSYMMETRY S\nINVARIANT Inv",
        want: Want::Fails(76, "Inv", (3, 5, 3), &[r#"{"x":"(a :> 0 @@ b :> 0)"}"#, r#"{"x":"(a :> 1 @@ b :> 0)"}"#, r#"{"x":"(a :> 1 @@ b :> 1)"}"#]),
    },
}

crate::support::case_tests! {
    /// TLC asks that a bound is a set before it evaluates the next one. The loop over the
    /// members once raised the error without saying it was TLC's
    a_bound_that_is_no_set, agrees;
    exists_order => Case {
        body: r#"VARIABLE x
Init == x = 0
Next == \E i \in (IF x = 1 THEN x ELSE {1}), j \in (IF x = 1 THEN <<1>>[2] ELSE {1}) : x' = i"#,
        cfg: "",
        want: Want::Stops(75, "next_evaluation", (2, 2, 2), &[r#"{"x":"0"}"#, r#"{"x":"1"}"#]),
    },
    exists_reordered => Case {
        body: r#"VARIABLE x
Init == x = 0
Next == \E j \in (IF x = 1 THEN <<1>>[2] ELSE {1}), i \in (IF x = 1 THEN x ELSE {1}) : x' = i"#,
        cfg: "",
        want: Want::Stops(75, "next_evaluation", (2, 2, 2), &[r#"{"x":"0"}"#, r#"{"x":"1"}"#]),
    },
    assigned_in => Case {
        body: r#"VARIABLE x
Init == x = 0
Next == x' \in (IF x = 1 THEN <<1>> ELSE {1}) \/ x' = 7"#,
        cfg: "",
        want: Want::Stops(75, "next_evaluation", (3, 3, 2), &[r#"{"x":"0"}"#, r#"{"x":"1"}"#]),
    },
    state_part => Case {
        body: r#"VARIABLE x
Init == x = <<0, {1}>>
Next == \E i \in x[2] : x' = IF i = 2 THEN <<1, 1>> ELSE <<1, {2}>>"#,
        cfg: "",
        want: Want::Stops(75, "next_evaluation", (3, 3, 3), &[r#"{"x":"<<0, {1}>>"}"#, r#"{"x":"<<1, {2}>>"}"#, r#"{"x":"<<1, 1>>"}"#]),
    },
    past_an_empty_bound => Case {
        body: r#"VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == \A i \in {}, j \in (IF x = 1 THEN 1 ELSE {1}) : i = 1"#,
        cfg: "INVARIANT Inv",
        want: Want::Fails(76, "Inv", (2, 2, 2), &[r#"{"x":"0"}"#, r#"{"x":"1"}"#]),
    },
    filter => Case {
        body: r#"VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == {i \in (IF x = 2 THEN "a" ELSE {1}) : i = 1} = {1}"#,
        cfg: "INVARIANT Inv",
        want: Want::Fails(76, "Inv", (3, 3, 3), &[r#"{"x":"0"}"#, r#"{"x":"1"}"#, r#"{"x":"2"}"#]),
    },
    map => Case {
        body: r#"VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == {i + 1 : i \in (IF x = 2 THEN [a |-> 1] ELSE {1})} = {2}"#,
        cfg: "INVARIANT Inv",
        want: Want::Fails(76, "Inv", (3, 3, 3), &[r#"{"x":"0"}"#, r#"{"x":"1"}"#, r#"{"x":"2"}"#]),
    },
    choose => Case {
        body: r#"VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == (CHOOSE i \in (IF x = 2 THEN x ELSE {1}) : TRUE) = 1"#,
        cfg: "INVARIANT Inv",
        want: Want::Fails(76, "Inv", (3, 3, 3), &[r#"{"x":"0"}"#, r#"{"x":"1"}"#, r#"{"x":"2"}"#]),
    },
    constructor => Case {
        body: r#"VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == [i \in (IF x = 2 THEN x ELSE {1}) |-> 0] = <<0>>"#,
        cfg: "INVARIANT Inv",
        want: Want::Fails(76, "Inv", (3, 3, 3), &[r#"{"x":"0"}"#, r#"{"x":"1"}"#, r#"{"x":"2"}"#]),
    },
    function_set_domain => Case {
        body: r#"VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == Cardinality([(IF x = 1 THEN 1 ELSE {1}) -> {1}]) = 1"#,
        cfg: "INVARIANT Inv",
        want: Want::Fails(76, "Inv", (2, 2, 2), &[r#"{"x":"0"}"#, r#"{"x":"1"}"#]),
    },
    function_set_range => Case {
        body: r#"VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == [1..1 -> (IF x = 1 THEN 1 ELSE {1})] = {<<1>>}"#,
        cfg: "INVARIANT Inv",
        want: Want::Fails(76, "Inv", (2, 2, 2), &[r#"{"x":"0"}"#, r#"{"x":"1"}"#]),
    },
}

crate::support::case_tests! {
    /// One case of each rule on the `rustc` runner too
    both_compiled_backends, agrees_everywhere;
    bound_that_is_no_set => Case {
        body: r#"VARIABLE x
Init == x = 0
Next == \E i \in (IF x = 1 THEN x ELSE {1}), j \in (IF x = 1 THEN <<1>>[2] ELSE {1}) : x' = i"#,
        cfg: "",
        want: Want::Stops(75, "next_evaluation", (2, 2, 2), &[r#"{"x":"0"}"#, r#"{"x":"1"}"#]),
    },
}

crate::support::case_tests! {
    /// TLC reads a function on `1..n`, and the empty one, as a sequence. It fails on any other function,
    /// on a record and, but for `Len`, `Tail`, `SubSeq` and `\o`, on a string
    an_operand_read_as_a_sequence, agrees;
    len => Case {
        body: r#"VARIABLES d, x
Init == d \in {{}, {1}, {1, 2}} /\ x = 0
Next == UNCHANGED d /\ x < 2 /\ x' = Len([i \in d |-> 7])"#,
        cfg: "",
        want: Want::Passes((5, 7, 2)),
    },
    len_of_a_hole => Case {
        body: r#"VARIABLES d, x
Init == d \in {{1}, {2}} /\ x = 0
Next == UNCHANGED d /\ x < 2 /\ x' = Len([i \in d |-> 7])"#,
        cfg: "",
        want: Want::Stops(255, "next_evaluation", (3, 3, 2), &[r#"{"d":"{2}","x":"0"}"#]),
    },
    len_of_a_kind => Case {
        body: r#"VARIABLES r, x
Init == r \in {1, 2} /\ x = 0
Next == UNCHANGED r /\ x' = IF x = 0 THEN 1 ELSE Len(r)"#,
        cfg: "",
        want: Want::Stops(255, "next_evaluation", (4, 4, 2), &[r#"{"r":"1","x":"0"}"#, r#"{"r":"1","x":"1"}"#]),
    },
    head_of_none => Case {
        body: r#"VARIABLES d, x
Init == d \in {{1}, {}} /\ x = 0
Next == UNCHANGED d /\ x' = Head([i \in d |-> i + 3])"#,
        cfg: "",
        want: Want::Stops(255, "next_evaluation", (2, 2, 1), &[r#"{"d":"{}","x":"0"}"#]),
    },
    tail => Case {
        body: r#"VARIABLES d, x
Init == d \in {{1}, {1, 2}} /\ x = <<>>
Next == UNCHANGED d /\ x' = Tail([i \in d |-> i + 3])"#,
        cfg: "",
        want: Want::Passes((3, 5, 2)),
    },
    append_to_a_string => Case {
        body: r#"VARIABLES s, x
Init == s \in {"ab", "c"} /\ x = 0
Next == UNCHANGED s /\ x' = Append(s, 1)"#,
        cfg: "",
        want: Want::Stops(255, "next_evaluation", (2, 2, 1), &[r#"{"s":"\"ab\"","x":"0"}"#]),
    },
    concat => Case {
        body: r#"VARIABLES d, x
Init == d \in {{1}, {1, 2}, {}} /\ x = <<>>
Next == UNCHANGED d /\ Len(x) < 4 /\ x' = [i \in d |-> i + 3] \o x"#,
        cfg: "",
        want: Want::Passes((9, 10, 5)),
    },
    sub_seq => Case {
        body: r#"VARIABLES d, x
Init == d \in {{1, 2, 3}, {1, 2}} /\ x = <<>>
Next == UNCHANGED d /\ x' = SubSeq([i \in d |-> i + 3], 2, 3)"#,
        cfg: "",
        want: Want::Stops(255, "next_evaluation", (2, 2, 1), &[r#"{"d":"{1, 2}","x":"<<>>"}"#]),
    },
    select => Case {
        body: r#"VARIABLES d, x
Init == d \in {{1, 2, 3}, {1, 2}} /\ x = <<>>
Next == UNCHANGED d /\ x' = SelectSeq([i \in d |-> i + 3], LAMBDA v : v # 5)"#,
        cfg: "",
        want: Want::Passes((4, 6, 2)),
    },
    select_of_a_hole => Case {
        body: r#"VARIABLES d, x
Init == d \in {{1, 2, 3}, {1, 3}} /\ x = <<>>
Next == UNCHANGED d /\ x' = SelectSeq([i \in d |-> i + 3], LAMBDA v : v # 5)"#,
        cfg: "",
        want: Want::Stops(255, "next_evaluation", (2, 2, 1), &[r#"{"d":"{1, 3}","x":"<<>>"}"#]),
    },
    string_keys => Case {
        body: r#"VARIABLES d, x
Init == d \in {{"a"}, {}} /\ x = 0
Next == UNCHANGED d /\ x' = Len([i \in d |-> 1])"#,
        cfg: "",
        want: Want::Stops(255, "next_evaluation", (2, 3, 1), &[r#"{"d":"{\"a\"}","x":"0"}"#]),
    },
    in_seq => Case {
        body: r#"VARIABLES d, x
Init == d \in {{1}, {1, 2}} /\ x = 0
Next == UNCHANGED d /\ x < 3 /\ x' = x + 1
Inv == [i \in d |-> x] \in Seq(0..1)"#,
        cfg: "INVARIANT Inv",
        want: Want::Violates("Inv", (5, 5, 3), &[r#"{"d":"{1}","x":"0"}"#, r#"{"d":"{1}","x":"1"}"#, r#"{"d":"{1}","x":"2"}"#]),
    },
    in_a_record => Case {
        body: r#"VARIABLES d, x
Init == d \in {{1}, {1, 2}} /\ x = [q |-> <<>>]
Next == UNCHANGED d /\ x' = [q |-> [i \in d |-> Len(x.q)]]
Inv == x \in [q : Seq(0..1)]"#,
        cfg: "INVARIANT Inv",
        want: Want::Violates("Inv", (6, 6, 3), &[r#"{"d":"{1, 2}","x":"[q |-> <<>>]"}"#, r#"{"d":"{1, 2}","x":"[q |-> <<0, 0>>]"}"#, r#"{"d":"{1, 2}","x":"[q |-> <<2, 2>>]"}"#]),
    },
    tail_of_two_kinds => Case {
        body: r#"VARIABLES d, x
Init == d \in {{1, 2}, {1, 2, 3}} /\ x = <<>>
Next == UNCHANGED d /\ x' = Tail([i \in d |-> IF i = 2 THEN {i} ELSE i])"#,
        cfg: "",
        want: Want::Passes((4, 6, 2)),
    },
    under_a_view => Case {
        body: r#"VARIABLES d, x
Init == d \in {{1}, {1, 2}} /\ x = 0
Next == UNCHANGED d /\ x < 2 /\ x' = x + 1
V == <<Len([i \in d |-> 1]), x>>"#,
        cfg: "VIEW V",
        want: Want::Passes((6, 6, 3)),
    },
    under_symmetry => Case {
        body: r#"CONSTANT P
VARIABLES d, x
Init == d \in {{1, 2}, {1, 2, 3}} /\ x = <<>>
Next == UNCHANGED d /\ \E p \in P : x' = Append([i \in d |-> p], p)
S == Permutations(P)"#,
        cfg: "CONSTANT P = {a, b}\nSYMMETRY S",
        want: Want::Passes((4, 10, 2)),
    },
    fold => Case {
        body: r#"EXTENDS Integers, Sequences, SequencesExt
VARIABLES d, x
Init == d \in {{1}, {1, 2}} /\ x = 0
Next == UNCHANGED d /\ x' = FoldLeft(LAMBDA a, b : a + b, 0, [i \in d |-> i + 1])"#,
        cfg: "",
        want: Want::Passes((4, 6, 2)),
    },
    fold_of_a_hole => Case {
        body: r#"EXTENDS Integers, Sequences, SequencesExt
VARIABLES d, x
Init == d \in {{1}, {1, 3}} /\ x = 0
Next == UNCHANGED d /\ x' = FoldLeft(LAMBDA a, b : a + b, 0, [i \in d |-> i + 1])"#,
        cfg: "",
        want: Want::Stops(255, "next_evaluation", (3, 3, 2), &[r#"{"d":"{1, 3}","x":"0"}"#]),
    },
}

crate::support::case_tests! {
    /// TLC finds a function on `1..n` in a product of `n` factors by its parts, and any other on
    /// integers outside. It fails on one with a key that is no integer
    a_function_in_a_product, agrees;
    by_its_parts => Case {
        body: r#"VARIABLES d, x
Init == d \in {{1}, {1, 2}, {}} /\ x = 0
Next == UNCHANGED d /\ x < 2 /\ x' = IF [i \in d |-> i] \in Nat \X {2, 3} THEN 1 ELSE 2"#,
        cfg: "",
        want: Want::Passes((6, 7, 2)),
    },
    a_string_key => Case {
        body: r#"VARIABLES d, x
Init == d \in {{"a"}, {}} /\ x = 0
Next == UNCHANGED d /\ x < 2 /\ x' = IF [i \in d |-> i] \in Nat \X {2, 3} THEN 1 ELSE 2"#,
        cfg: "",
        want: Want::Stops(75, "next_evaluation", (3, 3, 2), &[r#"{"d":"{\"a\"}","x":"0"}"#]),
    },
    integer_keys => Case {
        body: r#"VARIABLES d, x
Init == d \in {{2, 3}, {0}, {1, 2, 3}} /\ x = 0
Next == UNCHANGED d /\ x < 2 /\ x' = IF [i \in d |-> i] \in Nat \X {2, 3} THEN 1 ELSE 2"#,
        cfg: "",
        want: Want::Passes((6, 6, 2)),
    },
    in_a_tuple => Case {
        body: r#"VARIABLES d, x
Init == d \in {{1, 2}} /\ x = 0
Next == d' = {1} \cup d /\ x < 2 /\ x' = IF <<[i \in d |-> i], 1>> \in (Nat \X {2, 3}) \X Nat THEN 1 ELSE 2"#,
        cfg: "",
        want: Want::Passes((2, 3, 2)),
    },
    a_part_of_another_kind => Case {
        body: r#"VARIABLES d, x
Init == d \in {{1}, {1, 2}} /\ x = 0
Next == UNCHANGED d /\ x < 2 /\ x' = IF [i \in d |-> IF i = 1 THEN "a" ELSE 2] \in Nat \X {2, 3} THEN 1 ELSE 2"#,
        cfg: "",
        want: Want::Stops(75, "next_evaluation", (3, 3, 2), &[r#"{"d":"{1, 2}","x":"0"}"#]),
    },
    in_a_set => Case {
        body: r#"VARIABLES d, x
Init == d \in {{1}, {1, 2}} /\ x = 0
Next == UNCHANGED d /\ x < 2 /\ x' = IF {[i \in d |-> i]} \subseteq Nat \X {2, 3} THEN 1 ELSE 2"#,
        cfg: "",
        want: Want::Passes((4, 5, 2)),
    },
    a_value_of_two_kinds => Case {
        body: r#"VARIABLES d, x
Init == d \in {{1}, {1, 2}} /\ x = 0
Next == UNCHANGED d /\ x < 2 /\ x' = IF (IF x = 0 THEN [i \in d |-> i] ELSE "s") \in Nat \X {2, 3} THEN 1 ELSE 2"#,
        cfg: "",
        want: Want::Stops(75, "next_evaluation", (4, 4, 2), &[r#"{"d":"{1, 2}","x":"0"}"#, r#"{"d":"{1, 2}","x":"1"}"#]),
    },
    in_a_record => Case {
        body: r#"VARIABLES d, x
Init == d \in {{1}, {1, 2}} /\ x = [k |-> <<1, 2>>]
Next == UNCHANGED d /\ x' = [k |-> [i \in d |-> i]]
Inv == x \in [k : {1} \X {2}]"#,
        cfg: "INVARIANT Inv",
        want: Want::Violates("Inv", (3, 3, 2), &[r#"{"d":"{1}","x":"[k |-> <<1, 2>>]"}"#, r#"{"d":"{1}","x":"[k |-> <<1>>]"}"#]),
    },
}

crate::support::case_tests! {
    /// A key known only while the check runs reads or updates whichever record the value is, and an
    /// update of a field that record lacks leaves it as it is
    a_record_field_a_run_chooses, agrees;
    read => Case {
        body: r#"VARIABLES x, key
Init == x = [f |-> 0] /\ key \in {"f", "g", "h"}
Next == UNCHANGED key /\ x' \in {[f |-> 1], [g |-> 0, h |-> 2]} /\ x[key] < 9"#,
        cfg: "",
        want: Want::Stops(75, "next_evaluation", (5, 5, 2), &[r#"{"key":"\"g\"","x":"[f |-> 0]"}"#]),
    },
    parts_of_two_kinds => Case {
        body: r#"VARIABLES x, key
Init == x = [f |-> 0] /\ key \in {"g", "f"}
Next == key' \in {"f", "g", "h"} /\ x' \in {[f |-> 1], [g |-> 0, h |-> <<2>>]} /\ x[key] = x[key]"#,
        cfg: "",
        want: Want::Stops(75, "next_evaluation", (8, 8, 2), &[r#"{"key":"\"g\"","x":"[f |-> 0]"}"#]),
    },
    update_by_name => Case {
        body: r#"VARIABLES x, key
Init == x = [f |-> 0] /\ key \in {"g", "f"}
Next == UNCHANGED key /\ x' \in {[f |-> 1], [g |-> 0, h |-> 2], [x EXCEPT !["h"] = 7], [x EXCEPT !.g = 4]}"#,
        cfg: "",
        want: Want::Passes((12, 42, 4)),
    },
    through_a_constructor => Case {
        body: r#"VARIABLES x, key
Init == x = [f |-> 0] /\ key \in {"g", "f", "z"}
Next == UNCHANGED key /\ x' \in {[f |-> 1], [g |-> 0, h |-> 2], [k \in DOMAIN x \cup {key} |-> IF k \in DOMAIN x THEN x[k] ELSE 6]}"#,
        cfg: "",
        want: Want::Passes((15, 46, 3)),
    },
    under_a_view => Case {
        body: r#"VARIABLES x, key
Init == x = [f |-> 0] /\ key \in {"g", "f"}
Next == UNCHANGED key /\ x' \in {[f |-> 1], [g |-> 0, h |-> 2], [x EXCEPT ![key] = 6]}
V == <<x, key = "f">>
Inv == x[CHOOSE k \in DOMAIN x : TRUE] < 6"#,
        cfg: "VIEW V\nINVARIANT Inv",
        want: Want::Violates("Inv", (4, 4, 2), &[r#"{"key":"\"f\"","x":"[f |-> 0]"}"#, r#"{"key":"\"f\"","x":"[f |-> 6]"}"#]),
    },
    under_symmetry => Case {
        body: r#"CONSTANT P
VARIABLES x, key
Init == x = [f |-> {}] /\ key \in {"g", "f"}
Next == UNCHANGED key /\ x' \in {[f |-> p] : p \in P} \cup {[g |-> p, h |-> {p}] : p \in P} \cup {[x EXCEPT ![key] = p] : p \in P}
S == Permutations(P)"#,
        cfg: "CONSTANT P = {a, b}\nSYMMETRY S",
        want: Want::Passes((7, 33, 3)),
    },
}

crate::support::case_tests! {
    /// TLC keeps a function, record set, function set or product over a non-set unbuilt, and fails only
    /// where something lists it, after it counted the successor. `DOMAIN` of such a function lists nothing.
    /// Where TLC then ends with a `RuntimeException` (exit 1), the answer is the evaluation error it holds
    a_value_tlc_leaves_lazy, agrees_by_default;
    function => Case {
        body: r#"VARIABLES g, x
Init == g = {1} /\ x = 0
Next == x < 2 /\ x' = x + 1 /\ g' = IF x = 0 THEN 5 ELSE [p \in g |-> 1]"#,
        cfg: "",
        want: Want::Stops(75, "next_evaluation", (2, 3, 2), &[r#"{"g":"{1}","x":"0"}"#, r#"{"g":"5","x":"1"}"#]),
    },
    in_a_tuple => Case {
        body: r#"VARIABLES g, x
Init == g = {1} /\ x = 0
Next == x < 2 /\ x' = x + 1 /\ g' = IF x = 0 THEN 5 ELSE <<[p \in g |-> 1]>>"#,
        cfg: "",
        want: Want::Stops(75, "next_evaluation", (2, 3, 2), &[r#"{"g":"{1}","x":"0"}"#, r#"{"g":"5","x":"1"}"#]),
    },
    domain => Case {
        body: r#"VARIABLES g, x
Init == g = {1} /\ x = 0
Next == x < 2 /\ x' = x + 1 /\ g' = IF x = 0 THEN 5 ELSE DOMAIN [p \in g |-> 1]"#,
        cfg: "",
        want: Want::Passes((3, 3, 3)),
    },
    two_bounds => Case {
        body: r#"VARIABLES g, x
Init == g = {1} /\ x = 0
Next == x < 2 /\ x' = x + 1 /\ g' = IF x = 0 THEN 5 ELSE [p \in g, q \in {1} |-> 1]"#,
        cfg: "",
        want: Want::Stops(75, "next_evaluation", (2, 3, 2), &[r#"{"g":"{1}","x":"0"}"#, r#"{"g":"5","x":"1"}"#]),
    },
    product => Case {
        body: r#"VARIABLES g, x
Init == g = {1} /\ x = 0
Next == x < 2 /\ x' = x + 1 /\ g' = IF x = 0 THEN 5 ELSE g \X g"#,
        cfg: "",
        want: Want::Stops(75, "next_evaluation", (2, 3, 2), &[r#"{"g":"{1}","x":"0"}"#, r#"{"g":"5","x":"1"}"#]),
    },
    records => Case {
        body: r#"VARIABLES g, x
Init == g = {1} /\ x = 0
Next == x < 2 /\ x' = x + 1 /\ g' = IF x = 0 THEN 5 ELSE [a : g]"#,
        cfg: "",
        want: Want::Stops(75, "next_evaluation", (2, 3, 2), &[r#"{"g":"{1}","x":"0"}"#, r#"{"g":"5","x":"1"}"#]),
    },
    functions => Case {
        body: r#"VARIABLES g, x
Init == g = {1} /\ x = 0
Next == x < 2 /\ x' = x + 1 /\ g' = IF x = 0 THEN 5 ELSE [g -> g]"#,
        cfg: "",
        want: Want::Stops(75, "next_evaluation", (2, 3, 2), &[r#"{"g":"{1}","x":"0"}"#, r#"{"g":"5","x":"1"}"#]),
    },
    applied => Case {
        body: r#"VARIABLES g, x
Init == g = {1} /\ x = 0
Next == x < 2 /\ x' = x + 1 /\ g' = IF x = 0 THEN 5 ELSE [p \in g |-> 1][1]"#,
        cfg: "",
        want: Want::Stops(75, "next_evaluation", (2, 2, 2), &[r#"{"g":"{1}","x":"0"}"#, r#"{"g":"5","x":"1"}"#]),
    },
    mapped => Case {
        body: r#"VARIABLES g, x
Init == g = {1} /\ x = 0
Next == x < 2 /\ x' = x + 1 /\ g' = IF x = 0 THEN 5 ELSE {p + 1 : p \in g}"#,
        cfg: "",
        want: Want::Stops(75, "next_evaluation", (2, 2, 2), &[r#"{"g":"{1}","x":"0"}"#, r#"{"g":"5","x":"1"}"#]),
    },
}

crate::support::case_tests! {
    /// A function may take a tuple apart in one bound and not in another, in any order
    a_tuple_bound_beside_another, agrees;
    pair_first_member => Case {
        body: r#"VARIABLE d
Init == d \in {{<<1, 2>>}, {<<1, 2>>, <<3, 4>>}}
Next == UNCHANGED d
Inv == /\ DOMAIN [z \in {0}, <<x, y>> \in d |-> x + y + z] = {<<0, e>> : e \in d}
       /\ [z \in {0}, <<x, y>> \in d |-> x + y + z][<<0, <<1, 2>>>>] = 3"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((2, 4, 1)),
    },
    stored => Case {
        body: r#"VARIABLES d, x
Init == d \in {{<<1, 2>>}, {<<1, 2>>, <<3, 4>>}} /\ x = 0
Next == UNCHANGED d /\ x' = [<<a, b>> \in d, z \in {5, 6} |-> <<a, z>>]"#,
        cfg: "",
        want: Want::Passes((4, 6, 2)),
    },
    longer_tuple => Case {
        body: r#"VARIABLES d, x
Init == d \in {{<<1, 2>>}, {<<1, 2, 3>>, <<3, 4>>}} /\ x = 0
Next == UNCHANGED d /\ x' = [<<a, b>> \in d, z \in {5, 6} |-> <<a, z>>]"#,
        cfg: "",
        want: Want::Passes((4, 6, 2)),
    },
    two_tuples => Case {
        body: r#"VARIABLES d, x
Init == d \in {{<<1, 2>>}, {<<1, 2>>, <<3, 4>>}} /\ x = 0
Next == UNCHANGED d /\ x' = [<<a, b>> \in d, <<p, q>> \in {<<8, 9>>}, z \in {5} |-> <<a, z, q>>]"#,
        cfg: "",
        want: Want::Passes((4, 6, 2)),
    },
    in_a_record => Case {
        body: r#"VARIABLES d, x
Init == d \in {{<<1, 2>>}, {<<1, 2>>, <<3, 4>>}} /\ x = 0
Next == UNCHANGED d /\ x' = [f |-> [<<a, b>> \in d, z \in {5, 6} |-> <<a, z>>]][IF x = 0 THEN "f" ELSE "f"][<<<<3, 4>>, 5>>]"#,
        cfg: "",
        want: Want::Stops(75, "next_evaluation", (2, 2, 1), &[r#"{"d":"{<<1, 2>>}","x":"0"}"#]),
    },
    empty => Case {
        body: r#"VARIABLES d, x
Init == d \in {{}, {<<1, 2>>, <<3, 4>>}} /\ x = 0
Next == UNCHANGED d /\ x' = [<<a, b>> \in d, z \in {1} |-> a]"#,
        cfg: "",
        want: Want::Passes((4, 6, 2)),
    },
    updated => Case {
        body: r#"VARIABLES d, x
Init == d \in {{<<1, 2>>}, {<<1, 2>>, <<3, 4>>}} /\ x = 0
Next == UNCHANGED d /\ x' = [[<<a, b>> \in d, z \in {5, 6} |-> <<a, z>>] EXCEPT ![<<<<3, 4>>, 6>>] = <<0, 0>>]"#,
        cfg: "",
        want: Want::Passes((4, 6, 2)),
    },
    missing_key => Case {
        body: r#"VARIABLES d, x
Init == d \in {{<<1, 2>>}, {<<1, 2>>, <<3, 4>>}} /\ x = 0
Next == UNCHANGED d /\ x' = [<<a, b>> \in d, z \in {5, 6} |-> <<a, z>>][<<<<3, 4>>, 6>>]"#,
        cfg: "",
        want: Want::Stops(75, "next_evaluation", (2, 2, 1), &[r#"{"d":"{<<1, 2>>}","x":"0"}"#]),
    },
}

crate::support::case_tests! {
    /// The members of a set of functions come from the domain and range of the run, in the order TLC
    /// lists them
    functions_over_sets_a_run_decides, agrees;
    count => Case {
        body: r#"VARIABLES ks, x
Init == ks = {} /\ x = 0
Next == \E k \in SUBSET {1, 2, 3} : ks' = k /\ x' = Cardinality([ks -> ks])"#,
        cfg: "",
        want: Want::Passes((25, 201, 3)),
    },
    many_ranges => Case {
        body: r#"VARIABLES ks, x
Init == ks = {} /\ x = {}
Next == \E k \in SUBSET {1, 2} : ks' = k /\ x' = [1..Cardinality(ks) -> {<<y, 3>> : y \in ks} \cup k]"#,
        cfg: "",
        want: Want::Stops(75, "next_evaluation", (6, 10, 3), &[r#"{"ks":"{}","x":"{}"}"#, r#"{"ks":"{1}","x":"{<<>>}"}"#]),
    },
    chosen => Case {
        body: r#"VARIABLES ks, x
Init == ks = {1, 2} /\ x = <<1, 2>>
Next == \E k \in {{1, 3}, {2, 4}, {5, 6}} : ks' = k /\ x' = CHOOSE f \in [1..2 -> ks] : f[1] # f[2]"#,
        cfg: "",
        want: Want::Passes((13, 40, 3)),
    },
    none_to_choose => Case {
        body: r#"VARIABLES ks, x
Init == ks = {1, 2} /\ x = 0
Next == \E k \in {{1, 3}, {2}, {5, 6}} : ks' = k /\ x' = CHOOSE f \in [1..2 -> ks] : f[1] # f[2]"#,
        cfg: "",
        want: Want::Stops(75, "next_evaluation", (4, 4, 2), &[r#"{"ks":"{1, 2}","x":"0"}"#, r#"{"ks":"{2}","x":"<<1, 2>>"}"#]),
    },
    no_order_kept => Case {
        body: r#"VARIABLES ks, x
Init == ks = {1, 2} /\ x = <<1, 1>>
Next == \E k \in {{1, 3}, {2}, {5, 6}} : ks' = k /\ x' = CHOOSE f \in [1..2 -> ks] : f[1] # f[2]"#,
        cfg: "",
        want: Want::Stops(75, "next_evaluation", (4, 4, 2), &[r#"{"ks":"{1, 2}","x":"<<1, 1>>"}"#, r#"{"ks":"{2}","x":"<<1, 2>>"}"#]),
    },
}

crate::support::case_tests! {
    /// TLC lists a powerset or a set of functions to compare it with the domain of a function
    a_function_set_over_a_lazy_domain, agrees;
    powerset => Case {
        body: r#"VARIABLES q
Init == q = <<>>
Next == Len(q) < 2 /\ q' \in {Append(q, [s \in SUBSET {1, 2} |-> Len(q)]), Append(q, [s \in SUBSET {1} |-> 0])}
Inv == \A i \in DOMAIN q : q[i] \in [SUBSET {1, 2} -> {0}]"#,
        cfg: "INVARIANT Inv",
        want: Want::Violates("Inv", (2, 2, 2), &[r#"{"q":"<<>>"}"#, r#"{"q":"<<({} :> 0 @@ {1} :> 0)>>"}"#]),
    },
    functions => Case {
        body: r#"VARIABLES q
Init == q = <<>>
Next == Len(q) < 2 /\ q' \in {Append(q, [s \in [{"a", "b"} -> {1, 2}] |-> s.a]), Append(q, [s \in [{"a"} -> {1}] |-> 0])}
Inv == \A i \in DOMAIN q : q[i] \in [[{"a", "b"} -> {1, 2}] -> {1, 2}] \cup [[{"a"} -> {1}] -> {0}]"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((7, 7, 3)),
    },
    under_symmetry => Case {
        body: r#"CONSTANT P
VARIABLES q
Init == q = <<>>
Next == Len(q) < 2 /\ \E p \in P : q' = Append(q, [s \in SUBSET P |-> p \in s])
Inv == \A i \in DOMAIN q : q[i] \in [SUBSET P -> BOOLEAN] /\ q[i] \notin [SUBSET {} -> BOOLEAN]
S == Permutations(P)"#,
        cfg: "CONSTANT P = {a, b}\nSYMMETRY S\nINVARIANT Inv",
        want: Want::Passes((4, 5, 3)),
    },
    nested => Case {
        body: r#"VARIABLES q
Init == q = <<>>
Next == Len(q) < 2 /\ q' = Append(q, [s \in SUBSET (SUBSET {1}) |-> Len(q)])
Inv == \A i \in DOMAIN q : q[i] \in [SUBSET (SUBSET {1}) -> {0}]"#,
        cfg: "INVARIANT Inv",
        want: Want::Violates("Inv", (3, 3, 3), &[r#"{"q":"<<>>"}"#, r#"{"q":"<<({} :> 0 @@ {{}} :> 0 @@ {{1}} :> 0 @@ {{}, {1}} :> 0)>>"}"#, r#"{"q":"<<({} :> 0 @@ {{}} :> 0 @@ {{1}} :> 0 @@ {{}, {1}} :> 0), ({} :> 1 @@ {{}} :> 1 @@ {{1}} :> 1 @@ {{}, {1}} :> 1)>>"}"#]),
    },
}

crate::support::case_tests! {
    /// The set map of a body that gives no value for any member is empty until the domain has one
    a_set_map_whose_body_always_fails, agrees;
    over_no_member => Case {
        body: r#"VARIABLES g, x
Init == g = {} /\ x = 0
Next == x < 2 /\ x' = x + 1 /\ g' = {p + 1 : p \in g}"#,
        cfg: "",
        want: Want::Passes((3, 3, 3)),
    },
    over_a_filter => Case {
        body: r#"VARIABLES g, x
Init == g = {} /\ x = 0
Next == x < 2 /\ x' = x + 1 /\ g' = {p.a : p \in {q \in g : q[1]}}"#,
        cfg: "",
        want: Want::Passes((3, 3, 3)),
    },
    over_a_member_a_run_adds => Case {
        body: r#"VARIABLES g, x
Init == g = {} /\ x = 0
Next == x < 2 /\ x' = x + 1 /\ g' = {p + 1 : p \in (IF x = 1 THEN {TRUE} ELSE {})}"#,
        cfg: "",
        want: Want::Stops(75, "next_evaluation", (2, 2, 2), &[r#"{"g":"{}","x":"0"}"#, r#"{"g":"{}","x":"1"}"#]),
    },
}

crate::support::case_tests! {
    /// A set that only ever holds no members, listed, filtered and stored again. Nothing says what kind
    /// a member would have
    a_set_of_members_no_value_has, agrees;
    a_filtered_product => Case {
        body: r#"VARIABLES x, y
Init == x = 0 /\ y = {}
Next == x' = 1 - x /\ y' = {p \in y \X y : FALSE}
Inv == x \in {0, 1}"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((2, 3, 2)),
    },
    a_filtered_powerset => Case {
        body: r#"VARIABLES x, y
Init == x = 0 /\ y = {}
Next == x' = 1 - x /\ y' = {s \in SUBSET y : FALSE}
Inv == x \in {0, 1}"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((2, 3, 2)),
    },
    a_filtered_powerset_by_its_members => Case {
        body: r#"VARIABLES x, y
Init == x = 0 /\ y = {}
Next == x' = 1 - x /\ y' = {s \in SUBSET y : s # {}}
Inv == x \in {0, 1}"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((2, 3, 2)),
    },
    a_map_to_tuples => Case {
        body: r#"VARIABLES x, y
Init == x = 0 /\ y = {}
Next == x' = 1 - x /\ y' = {<<p, x>> : p \in y}"#,
        cfg: "",
        want: Want::Passes((2, 3, 2)),
    },
    inside_a_sequence => Case {
        body: r#"VARIABLES x, y
Init == x = 0 /\ y = <<{}>>
Next == x' = 1 - x /\ y' = <<{p \in y[1] \X {x} : TRUE}>>"#,
        cfg: "",
        want: Want::Passes((2, 3, 2)),
    },
    inside_a_record => Case {
        body: r#"VARIABLES x, y
Init == x = 0 /\ y = [a |-> {}]
Next == x' = 1 - x /\ y' = [y EXCEPT !.a = {p \in [f : @, g : @] : TRUE}]"#,
        cfg: "",
        want: Want::Passes((2, 3, 2)),
    },
}

crate::support::case_tests! {
    /// A fold whose accumulator grows on one side each round, over a sequence whose length a run
    /// decides
    a_fold_whose_bound_grows_by_turns, agrees;
    a_difference => Case {
        body: r#"EXTENDS Integers, Sequences, SequencesExt
VARIABLES d, x
Init == d \in {<<1, 4>>, <<1, 4, 9>>} /\ x = 0
Next == UNCHANGED d /\ x' = FoldRight(LAMBDA a, b : a - b, d, 0)"#,
        cfg: "",
        want: Want::Passes((4, 6, 2)),
    },
    a_difference_over_a_function => Case {
        body: r#"EXTENDS Integers, Sequences, SequencesExt
VARIABLES d, x
Init == d \in {{1, 2}, {1, 2, 3}} /\ x = 0
Next == UNCHANGED d /\ x' = FoldRight(LAMBDA a, b : a - b, [i \in d |-> i], 0)"#,
        cfg: "",
        want: Want::Passes((4, 6, 2)),
    },
    swapped_operands => Case {
        body: r#"EXTENDS Integers, Sequences, SequencesExt
VARIABLES d, x
Init == d \in {<<1, 4>>, <<4, 1, 9>>} /\ x = 0
Next == UNCHANGED d /\ x' = FoldRight(LAMBDA a, b : b - a, d, 0)"#,
        cfg: "",
        want: Want::Passes((4, 6, 2)),
    },
    inside_a_sequence => Case {
        body: r#"EXTENDS Integers, Sequences, SequencesExt
VARIABLES d, x
Init == d \in {<<1, 4>>, <<4, 1, 9>>} /\ x = <<0>>
Next == UNCHANGED d /\ x' = FoldRight(LAMBDA a, b : <<a - b[1]>>, d, <<0>>)"#,
        cfg: "",
        want: Want::Passes((4, 6, 2)),
    },
    inside_a_record => Case {
        body: r#"EXTENDS Integers, Sequences, SequencesExt
VARIABLES d, x
Init == d \in {<<1, 4>>, <<4, 1, 9>>} /\ x = [n |-> 0, m |-> 0]
Next == UNCHANGED d /\ x' = FoldRight(LAMBDA a, b : [n |-> a - b.m, m |-> b.n - a], d, [n |-> 0, m |-> 0])"#,
        cfg: "",
        want: Want::Passes((4, 6, 2)),
    },
    over_a_set => Case {
        body: r#"EXTENDS Integers, FiniteSets, FiniteSetsExt
VARIABLES d, x
Init == d \in {{1, 4}, {1, 4, 9}} /\ x = 0
Next == UNCHANGED d /\ x' = FoldSet(LAMBDA a, b : 10 - (a + b), 0, d)"#,
        cfg: "",
        want: Want::Passes((4, 6, 2)),
    },
    a_difference_either_way => Case {
        body: r#"EXTENDS Integers, Sequences, SequencesExt
VARIABLES d, x
Init == d \in {<<1, 4>>, <<4, 1, 9>>} /\ x = 0
Next == UNCHANGED d /\ x' = FoldRight(LAMBDA a, b : IF b > 0 THEN a - b ELSE b - a, d, 0)"#,
        cfg: "",
        want: Want::Passes((4, 6, 2)),
    },
}

crate::support::case_tests! {
    /// An argument that reads or assigns a next state by a name: a parameter, a definition, a local one
    /// or the operator an instance was given. The layout has to see what it assigns
    an_argument_that_names_a_next_state, agrees;
    through_an_instance => Case {
        body: r#"CONSTANTS H, NB, NH, Calc(_,_)
VARIABLES hf, last
---- MODULE Inner ----
CONSTANT Calc(_,_)
VARIABLE last
Go == last = 0 /\ Calc([t |-> "g"], last')
====
I == INSTANCE Inner
CalcI(b, n) == LET h == CHOOSE h \in H : hf[h] = NB IN n = h /\ hf' = [hf EXCEPT ![h] = b]
Init == hf = [h \in H |-> NB] /\ last = 0
Next == I!Go"#,
        cfg: "CONSTANTS H = {1, 2}\nCalc <- CalcI\nNB = NB\nNH = NH",
        want: Want::Passes((2, 2, 2)),
    },
    an_action_by_its_name => Case {
        body: r#"VARIABLES hf, last
Go == hf' = [hf EXCEPT ![1] = [t |-> "g"]]
Wrap(A) == last = 0 /\ last' = 1 /\ A
Init == hf = [h \in {1, 2} |-> 0] /\ last = 0
Next == Wrap(Go)"#,
        cfg: "",
        want: Want::Passes((2, 2, 2)),
    },
    an_operator_and_a_primed_name => Case {
        body: r#"VARIABLES hf, last
Go(n) == hf' = [hf EXCEPT ![1] = [t |-> "g", s |-> n]]
Wrap(A(_), n) == n = 7 /\ last = 0 /\ A(n)
Init == hf = [h \in {1, 2} |-> 0] /\ last = 0
Next == Wrap(Go, last')"#,
        cfg: "",
        want: Want::Passes((2, 2, 2)),
    },
    a_condition_on_a_passed_name => Case {
        body: r#"VARIABLES hf, last
Go(n, c) == n = 1 /\ c /\ hf' = [hf EXCEPT ![n] = [t |-> "g", s |-> n]]
Wrap(n) == last = 0 /\ Go(n, n + 1 > 1)
Init == hf = [h \in {1, 2} |-> 0] /\ last = 0
Next == Wrap(last')"#,
        cfg: "",
        want: Want::Passes((2, 2, 2)),
    },
    a_set_over_a_passed_name => Case {
        body: r#"VARIABLES hf, last
Go(n, c) == n = 1 /\ c = {1} /\ hf' = [hf EXCEPT ![n] = [t |-> "g", s |-> c]]
Wrap(n) == last = 0 /\ Go(n, {m \in 1..3 : m = n})
Init == hf = [h \in {1, 2} |-> 0] /\ last = 0
Next == Wrap(last')"#,
        cfg: "",
        want: Want::Passes((2, 2, 2)),
    },
    a_passed_variable => Case {
        body: r#"VARIABLES hf, last
Put(h, v) == h' = v
Wrap(h, v) == Put(h, v)
Init == hf = [h \in {1, 2} |-> 0] /\ last = 0
Next == last = 0 /\ Wrap(last, 1) /\ Wrap(hf, [h \in {1, 2} |-> [s |-> h]])"#,
        cfg: "",
        want: Want::Passes((2, 2, 2)),
    },
    a_local_action => Case {
        body: r#"VARIABLES hf, last
Wrap(A) == last = 0 /\ last' = 1 /\ A
Init == hf = [h \in {1, 2} |-> 0] /\ last = 0
Next == LET Go(n) == hf' = [hf EXCEPT ![1] = [t |-> n]]
            G == Go("g")
            H(n) == G
        IN Wrap(H(1))"#,
        cfg: "",
        want: Want::Passes((2, 2, 2)),
    },
    a_recursive_action => Case {
        body: r#"VARIABLES hf, last
RECURSIVE Put(_, _)
Put(n, c) == IF n = 0 THEN hf' = [hf EXCEPT ![1] = [t |-> c]] ELSE Put(n - 1, c)
Wrap(A) == last = 0 /\ last' = 1 /\ A
Init == hf = [h \in {1, 2} |-> 0] /\ last = 0
Next == Wrap(Put(2, {last'}))"#,
        cfg: "",
        want: Want::Passes((2, 2, 2)),
    },
}

crate::support::case_tests! {
    /// IsFiniteSet of TLC's infinite sets, of a set held whole and of a value that is no set
    is_finite_set_of_any_kind, agrees;
    of_nat => Case {
        body: "VARIABLE x
Init == x = 0
Next == x' = IF IsFiniteSet(Nat) THEN 1 ELSE 2",
        cfg: "",
        want: Want::Passes((2, 3, 2)),
    },
    of_named_infinite_sets => Case {
        body: r#"VARIABLE x
S == Int
Init == x = 0
Next == x' = IF IsFiniteSet(S) \/ IsFiniteSet(STRING) THEN 1 ELSE 2"#,
        cfg: "",
        want: Want::Passes((2, 3, 2)),
    },
    of_an_integer => Case {
        body: r#"VARIABLES x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Inv == x = 0 \/ IsFiniteSet(x)"#,
        cfg: "INVARIANT Inv",
        want: Want::Fails(76, "Inv", (2, 2, 2), &[r#"{"x":"0"}"#, r#"{"x":"1"}"#]),
    },
    of_sets_of_two_kinds => Case {
        body: r#"VARIABLES v, x
Init == v = <<{1}>> /\ x = 0
Next == x < 2 /\ x' = x + 1 /\ (v' = <<{1}>> \/ v' = <<{"a"}>>)
Inv == \A i \in DOMAIN v : IsFiniteSet(v[i]) /\ IsFiniteSet(SUBSET v[i])"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((5, 7, 3)),
    },
    of_a_boolean => Case {
        body: r#"VARIABLES x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Inv == x = 0 \/ IsFiniteSet(x = 1)"#,
        cfg: "INVARIANT Inv",
        want: Want::Fails(76, "Inv", (2, 2, 2), &[r#"{"x":"0"}"#, r#"{"x":"1"}"#]),
    },
}

crate::support::case_tests! {
    /// An applied call gives the entry at the key alone, whatever returns the function: a
    /// definition, one inside another, a LET operator, an operator argument or a lambda
    applied_calls, agrees;
    from_a_definition => Case {
        body: r#"VARIABLES d
Init == d \in {{0}, {0, 1}}
Next == UNCHANGED d
F(s) == [i \in s |-> 1 \div (1 - i)]
Inv == F(d)[0] = 1"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((2, 4, 1)),
    },
    through_a_second_definition => Case {
        body: r#"VARIABLES d
Init == d \in {{0}, {0, 1}}
Next == UNCHANGED d
F(s) == [i \in s |-> 1 \div (1 - i)]
G(s, t) == F(s \cup t)
Inv == G(d, {0, 2})[0] = 1"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((2, 4, 1)),
    },
    from_a_let_operator => Case {
        body: r#"VARIABLES v
Init == v \in 0..1
Next == UNCHANGED v
Inv == LET H(s, k) == [i \in s |-> v \div (k - i)]
           J(k) == H({0, 1}, k) IN J(1)[0] = v"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((2, 4, 1)),
    },
    from_an_operator_argument => Case {
        body: r#"VARIABLES d
Init == d \in {{0}, {0, 1}}
Next == UNCHANGED d
F(s) == [i \in s |-> 1 \div (1 - i)]
Ap(G(_)) == G(d)[0]
Inv == Ap(F) = 1"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((2, 4, 1)),
    },
    from_a_lambda_argument => Case {
        body: r#"VARIABLES d
Init == d \in {{0}, {0, 1}}
Next == UNCHANGED d
Ap(G(_)) == G(d)[0]
Inv == Ap(LAMBDA s : [i \in s |-> 1 \div (1 - i)]) = 1"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((2, 4, 1)),
    },
    handed_to_an_operator => Case {
        body: r#"VARIABLES d
Init == d \in {{0}, {0, 1}}
Next == UNCHANGED d
F(s) == [i \in s |-> 1 \div (1 - i)]
H(g) == g[0]
Inv == H(F(d)) = 1"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((2, 4, 1)),
    },
    at_the_entry_that_fails => Case {
        body: r#"VARIABLES d
Init == d \in {{0}, {0, 1}}
Next == UNCHANGED d
F(s) == [i \in s |-> 1 \div (1 - i)]
Inv == F(d)[1] = 1"#,
        cfg: "INVARIANT Inv",
        want: Want::Fails(75, "Inv", (1, 1, 1), &[r#"{"d":"{0}"}"#]),
    },
    outside_the_domain => Case {
        body: r#"VARIABLES d
Init == d \in {{0}, {0, 1}}
Next == UNCHANGED d
F(s) == [i \in s |-> 1 \div (1 - i)]
Inv == F(d)[2] = 1"#,
        cfg: "INVARIANT Inv",
        want: Want::Fails(75, "Inv", (1, 1, 1), &[r#"{"d":"{0}"}"#]),
    },
    at_a_computed_key => Case {
        body: r#"VARIABLES s, i
F(S) == [k \in S |-> 10 \div k]
Init == s = {0, 1, 2} /\ i \in {1, 2}
Next == UNCHANGED <<s, i>>
Inv == F(s \cup {7})[i] = 10 \div i"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((2, 4, 1)),
    },
}

crate::support::case_tests! {
    /// TLC chooses the arm of an applied IF or CASE before it reads the key, and the arm's function
    /// stays unbuilt
    applied_choices, agrees;
    an_if => Case {
        body: r#"VARIABLES d
Init == d \in {{0}, {0, 1}}
Next == UNCHANGED d
Inv == (IF 1 \in d THEN [i \in d |-> 1 \div (1 - i)] ELSE [i \in d |-> 1])[0] = 1"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((2, 4, 1)),
    },
    inside_a_definition => Case {
        body: r#"VARIABLES d
Init == d \in {{0}, {0, 1}}
Next == UNCHANGED d
F(s) == IF 1 \in s THEN [i \in s |-> 1 \div (1 - i)] ELSE [i \in s |-> 1]
Inv == F(d)[1] = 1"#,
        cfg: "INVARIANT Inv",
        want: Want::Fails(75, "Inv", (1, 1, 1), &[r#"{"d":"{0}"}"#]),
    },
    beside_a_tuple => Case {
        body: r#"VARIABLES d
Init == d \in {{0}, {0, 1}}
Next == UNCHANGED d
F(s) == IF 1 \in s THEN [i \in s |-> 1 \div (1 - i)] ELSE <<4, 5>>
Inv == F(d)[IF 1 \in d THEN 0 ELSE 2] \in {1, 5}"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((2, 4, 1)),
    },
    nested => Case {
        body: r#"VARIABLES d
Init == d \in {{0}, {0, 1}, {0, 2}}
Next == UNCHANGED d
F(s) == IF 1 \in s THEN [i \in s |-> 1 \div (1 - i)] ELSE IF 2 \in s THEN [i \in s |-> 1 \div (2 - i)] ELSE [a |-> 5]
Inv == F(d)[IF d = {0} THEN "a" ELSE 0] \in {1, 0, 5}"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((3, 6, 1)),
    },
    before_a_failing_key => Case {
        body: r#"VARIABLES d
Init == d \in {{0}, {0, 1}}
Next == UNCHANGED d
F(s) == IF 1 \in s THEN [i \in s |-> 1 \div (1 - i)] ELSE [i \in s |-> 1]
Inv == F(d)[1 \div 0] = 1"#,
        cfg: "INVARIANT Inv",
        want: Want::Fails(75, "Inv", (1, 1, 1), &[]),
    },
    named_by_let => Case {
        body: r#"VARIABLES d
Init == d \in {{0}, {0, 1}}
Next == UNCHANGED d
Inv == LET g == IF 1 \in d THEN [i \in d |-> 1 \div (1 - i)] ELSE [i \in d |-> 1] IN g[0] = 1"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((2, 4, 1)),
    },
    a_case => Case {
        body: r#"VARIABLES d
Init == d \in {{0}, {0, 1}}
Next == UNCHANGED d
F(s) == CASE 1 \in s -> [i \in s |-> 1 \div (1 - i)] [] OTHER -> [i \in s |-> 1]
Inv == F(d)[0] = 1"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((2, 4, 1)),
    },
    under_a_view => Case {
        body: r#"VARIABLES d
Init == d \in {{0}, {0, 1}}
Next == UNCHANGED d
V == d
F(s) == IF 1 \in s THEN [i \in s |-> 1 \div (1 - i)] ELSE [i \in s |-> 1]
Inv == F(d)[0] = 1"#,
        cfg: "VIEW V\nINVARIANT Inv",
        want: Want::Passes((2, 4, 1)),
    },
    on_a_test_that_is_no_boolean => Case {
        body: r#"VARIABLES d
Init == d \in {{0}, {0, 1}}
Next == UNCHANGED d
F(s) == IF 5 THEN [i \in s |-> 1 \div (1 - i)] ELSE [i \in s |-> 1]
Inv == F(d)[0] = 1"#,
        cfg: "INVARIANT Inv",
        want: Want::Fails(75, "Inv", (1, 1, 1), &[r#"{"d":"{0}"}"#]),
    },
    of_functions_of_functions => Case {
        body: r#"VARIABLES d
Init == d \in {{0}, {0, 1}}
Next == UNCHANGED d
F(s) == IF 1 \in s THEN [i \in s |-> [j \in s |-> j \div (1 - i)]] ELSE [i \in s |-> [j \in s |-> 0]]
Inv == F(d)[0][0] = 0"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((2, 4, 1)),
    },
}

crate::support::case_tests! {
    /// TLC fails on an applied value that is no function before it reads the key
    applied_non_functions, agrees;
    a_model_value => Case {
        body: r#"CONSTANT m
VARIABLES d
Init == d \in {0, 1}
Next == UNCHANGED d
F(s) == IF s = 1 THEN m ELSE <<5>>
Inv == F(d)[1] = 5"#,
        cfg: "CONSTANT m = m\nINVARIANT Inv",
        want: Want::Fails(75, "Inv", (2, 2, 1), &[r#"{"d":"1"}"#]),
    },
    a_string => Case {
        body: r#"VARIABLES d
Init == d \in {0, 1}
Next == UNCHANGED d
F(s) == IF s = 1 THEN "abc" ELSE <<5>>
Inv == F(d)[1] = 5"#,
        cfg: "INVARIANT Inv",
        want: Want::Fails(75, "Inv", (2, 2, 1), &[r#"{"d":"1"}"#]),
    },
    a_set => Case {
        body: r#"VARIABLES d
Init == d \in {0, 1}
Next == UNCHANGED d
F(s) == IF s = 1 THEN {1, 2} ELSE <<5>>
Inv == F(d)[1] = 5"#,
        cfg: "INVARIANT Inv",
        want: Want::Fails(75, "Inv", (2, 2, 1), &[r#"{"d":"1"}"#]),
    },
    before_a_failing_key => Case {
        body: r#"VARIABLES d
Init == d \in {0, 1}
Next == UNCHANGED d
Inv == d = 0 \/ d[1 \div 0] = 5"#,
        cfg: "INVARIANT Inv",
        want: Want::Fails(75, "Inv", (2, 2, 1), &[r#"{"d":"1"}"#]),
    },
    a_typed_model_value => Case {
        body: r#"CONSTANT m_a
VARIABLES d
Init == d \in {0, 1}
Next == UNCHANGED d
Inv == d = 0 \/ m_a[d] = 5"#,
        cfg: "CONSTANT m_a = m_a\nINVARIANT Inv",
        want: Want::Fails(75, "Inv", (2, 2, 1), &[r#"{"d":"1"}"#]),
    },
    in_an_assignment => Case {
        body: "VARIABLES d
Init == d = 1
Next == d' = d[1]",
        cfg: "",
        want: Want::Stops(75, "next_evaluation", (1, 1, 1), &[r#"{"d":"1"}"#]),
    },
    in_a_guard => Case {
        body: r#"VARIABLES d
Init == d = 1
Next == d[1] /\ d' = 2"#,
        cfg: "",
        want: Want::Stops(75, "next_evaluation", (1, 1, 1), &[r#"{"d":"1"}"#]),
    },
    no_arm_of_a_case => Case {
        body: r#"VARIABLES d
Init == d \in {0, 1}
Next == UNCHANGED d
F(s) == CASE s = 0 -> [i \in {0, 1} |-> 1 \div (1 - i)] [] s = 7 -> <<1>>
Inv == F(d)[0] = 1"#,
        cfg: "INVARIANT Inv",
        want: Want::Fails(75, "Inv", (2, 2, 1), &[r#"{"d":"1"}"#]),
    },
}

crate::support::case_tests! {
    /// An EXCEPT of a function read out of another value, or chosen by an IF, finds its key by
    /// value however TLC holds the function
    updated_selections, agrees;
    a_field => Case {
        body: r#"VARIABLES f, r, q, n
D == {1, 2}
NoV == [t |-> "no"]
Zero == [i \in D |-> 0]
Init == f = [i \in D |-> 0] /\ r = [a |-> [i \in D |-> 0], b |-> {1}] /\ q = [k \in {"x","y"} |-> [i \in D |-> NoV]] /\ n = 0
Mk(s) == [i \in s |-> n]
Pick(a, b) == IF n = 1 THEN a ELSE b
Next == n < 2 /\ n' = n + 1 /\ f' = [f EXCEPT ![2] = n] /\ r' = [r EXCEPT !.a[1] = @ + 1] /\ UNCHANGED q
Inv == LET u == [r.a EXCEPT ![1] = @] IN u = u /\ u[1] = u[1]"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((3, 3, 3)),
    },
    an_entry => Case {
        body: r#"VARIABLES f, r, q, n
D == {1, 2}
NoV == [t |-> "no"]
Zero == [i \in D |-> 0]
Init == f = [i \in D |-> 0] /\ r = [a |-> [i \in D |-> 0], b |-> {1}] /\ q = [k \in {"x","y"} |-> [i \in D |-> NoV]] /\ n = 0
Mk(s) == [i \in s |-> n]
Pick(a, b) == IF n = 1 THEN a ELSE b
Next == n < 2 /\ n' = n + 1 /\ f' = [f EXCEPT ![2] = n] /\ r' = [r EXCEPT !.a[1] = @ + 1] /\ UNCHANGED q
Inv == LET u == [q["x"] EXCEPT ![1] = @] IN u = u /\ u[1] = u[1]"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((3, 3, 3)),
    },
    an_if => Case {
        body: r#"VARIABLES f, r, q, n
D == {1, 2}
NoV == [t |-> "no"]
Zero == [i \in D |-> 0]
Init == f = [i \in D |-> 0] /\ r = [a |-> [i \in D |-> 0], b |-> {1}] /\ q = [k \in {"x","y"} |-> [i \in D |-> NoV]] /\ n = 0
Mk(s) == [i \in s |-> n]
Pick(a, b) == IF n = 1 THEN a ELSE b
Next == n < 2 /\ n' = n + 1 /\ f' = [f EXCEPT ![2] = n] /\ r' = [r EXCEPT !.a[1] = @ + 1] /\ UNCHANGED q
Inv == LET u == [(IF n = 1 THEN f ELSE Zero) EXCEPT ![1] = @] IN u = u /\ u[1] = u[1]"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((3, 3, 3)),
    },
    an_operator_argument => Case {
        body: r#"VARIABLES f, r, q, n
D == {1, 2}
NoV == [t |-> "no"]
Zero == [i \in D |-> 0]
Init == f = [i \in D |-> 0] /\ r = [a |-> [i \in D |-> 0], b |-> {1}] /\ q = [k \in {"x","y"} |-> [i \in D |-> NoV]] /\ n = 0
Mk(s) == [i \in s |-> n]
Pick(a, b) == IF n = 1 THEN a ELSE b
Next == n < 2 /\ n' = n + 1 /\ f' = [f EXCEPT ![2] = n] /\ r' = [r EXCEPT !.a[1] = @ + 1] /\ UNCHANGED q
Inv == LET u == [Pick(f, Zero) EXCEPT ![1] = @] IN u = u /\ u[1] = u[1]"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((3, 3, 3)),
    },
    an_entry_of_a_tuple => Case {
        body: r#"VARIABLES f, r, q, n
D == {1, 2}
NoV == [t |-> "no"]
Zero == [i \in D |-> 0]
Init == f = [i \in D |-> 0] /\ r = [a |-> [i \in D |-> 0], b |-> {1}] /\ q = [k \in {"x","y"} |-> [i \in D |-> NoV]] /\ n = 0
Mk(s) == [i \in s |-> n]
Pick(a, b) == IF n = 1 THEN a ELSE b
Next == n < 2 /\ n' = n + 1 /\ f' = [f EXCEPT ![2] = n] /\ r' = [r EXCEPT !.a[1] = @ + 1] /\ UNCHANGED q
Inv == LET u == [<<f, Zero>>[n + 1] EXCEPT ![1] = @] IN u = u /\ u[1] = u[1]"#,
        cfg: "INVARIANT Inv",
        want: Want::Fails(76, "Inv", (3, 3, 3), &[r#"{"f":"<<0, 0>>","n":"0","q":"[x |-> <<[t |-> \"no\"], [t |-> \"no\"]>>, y |-> <<[t |-> \"no\"], [t |-> \"no\"]>>]","r":"[a |-> <<0, 0>>, b |-> {1}]"}"#, r#"{"f":"<<0, 0>>","n":"1","q":"[x |-> <<[t |-> \"no\"], [t |-> \"no\"]>>, y |-> <<[t |-> \"no\"], [t |-> \"no\"]>>]","r":"[a |-> <<1, 0>>, b |-> {1}]"}"#, r#"{"f":"<<0, 1>>","n":"2","q":"[x |-> <<[t |-> \"no\"], [t |-> \"no\"]>>, y |-> <<[t |-> \"no\"], [t |-> \"no\"]>>]","r":"[a |-> <<2, 0>>, b |-> {1}]"}"#]),
    },
    a_case => Case {
        body: r#"VARIABLES f, r, q, n
D == {1, 2}
NoV == [t |-> "no"]
Zero == [i \in D |-> 0]
Init == f = [i \in D |-> 0] /\ r = [a |-> [i \in D |-> 0], b |-> {1}] /\ q = [k \in {"x","y"} |-> [i \in D |-> NoV]] /\ n = 0
Mk(s) == [i \in s |-> n]
Pick(a, b) == IF n = 1 THEN a ELSE b
Next == n < 2 /\ n' = n + 1 /\ f' = [f EXCEPT ![2] = n] /\ r' = [r EXCEPT !.a[1] = @ + 1] /\ UNCHANGED q
Inv == LET u == [(CASE n = 1 -> f [] OTHER -> Mk(D)) EXCEPT ![1] = @] IN u = u /\ u[1] = u[1]"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((3, 3, 3)),
    },
    an_entry_of_a_written_function => Case {
        body: r#"VARIABLES f, r, q, n
D == {1, 2}
NoV == [t |-> "no"]
Zero == [i \in D |-> 0]
Init == f = [i \in D |-> 0] /\ r = [a |-> [i \in D |-> 0], b |-> {1}] /\ q = [k \in {"x","y"} |-> [i \in D |-> NoV]] /\ n = 0
Mk(s) == [i \in s |-> n]
Pick(a, b) == IF n = 1 THEN a ELSE b
Next == n < 2 /\ n' = n + 1 /\ f' = [f EXCEPT ![2] = n] /\ r' = [r EXCEPT !.a[1] = @ + 1] /\ UNCHANGED q
Inv == LET u == [[i \in D |-> [j \in D |-> n]][1] EXCEPT ![1] = @] IN u = u /\ u[1] = u[1]"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((3, 3, 3)),
    },
    a_field_of_a_written_record => Case {
        body: r#"VARIABLES f, r, q, n
D == {1, 2}
NoV == [t |-> "no"]
Zero == [i \in D |-> 0]
Init == f = [i \in D |-> 0] /\ r = [a |-> [i \in D |-> 0], b |-> {1}] /\ q = [k \in {"x","y"} |-> [i \in D |-> NoV]] /\ n = 0
Mk(s) == [i \in s |-> n]
Pick(a, b) == IF n = 1 THEN a ELSE b
Next == n < 2 /\ n' = n + 1 /\ f' = [f EXCEPT ![2] = n] /\ r' = [r EXCEPT !.a[1] = @ + 1] /\ UNCHANGED q
Inv == LET u == [[a |-> Mk(D)].a EXCEPT ![1] = @] IN u = u /\ u[1] = u[1]"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((3, 3, 3)),
    },
    the_head_of_a_sequence => Case {
        body: r#"VARIABLES f, r, q, n
D == {1, 2}
NoV == [t |-> "no"]
Zero == [i \in D |-> 0]
Init == f = [i \in D |-> 0] /\ r = [a |-> [i \in D |-> 0], b |-> {1}] /\ q = [k \in {"x","y"} |-> [i \in D |-> NoV]] /\ n = 0
Mk(s) == [i \in s |-> n]
Pick(a, b) == IF n = 1 THEN a ELSE b
Next == n < 2 /\ n' = n + 1 /\ f' = [f EXCEPT ![2] = n] /\ r' = [r EXCEPT !.a[1] = @ + 1] /\ UNCHANGED q
Inv == LET u == [Head(<<f>>) EXCEPT ![1] = @] IN u = u /\ u[1] = u[1]"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((3, 3, 3)),
    },
}

crate::support::case_tests! {
    /// An entry TLC never builds does not fail under an EXCEPT
    updated_unbuilt_entries, agrees;
    of_a_definition => Case {
        body: r#"VARIABLES f, n
D == {1, 2}
Bad(i) == IF i = 2 THEN <<>>[1] ELSE i
BadF == [i \in D |-> Bad(i)]
Mk(s) == [i \in s |-> Bad(i)]
Init == f = [i \in D |-> 0] /\ n = 0
Next == n < 2 /\ n' = n + 1 /\ UNCHANGED f
Inv == [Mk(D) EXCEPT ![1] = 5][1] = 5"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((3, 3, 3)),
    },
    of_an_inner_function => Case {
        body: r#"VARIABLES f, n
D == {1, 2}
Bad(i) == IF i = 2 THEN <<>>[1] ELSE i
BadF == [i \in D |-> Bad(i)]
Mk(s) == [i \in s |-> Bad(i)]
Init == f = [i \in D |-> 0] /\ n = 0
Next == n < 2 /\ n' = n + 1 /\ UNCHANGED f
Inv == [[i \in D |-> [j \in D |-> Bad(j)]][1] EXCEPT ![1] = 5][1] = 5"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((3, 3, 3)),
    },
    named_by_let => Case {
        body: r#"VARIABLES f, n
D == {1, 2}
Bad(i) == IF i = 2 THEN <<>>[1] ELSE i
BadF == [i \in D |-> Bad(i)]
Mk(s) == [i \in s |-> Bad(i)]
Init == f = [i \in D |-> 0] /\ n = 0
Next == n < 2 /\ n' = n + 1 /\ UNCHANGED f
Inv == LET u == [[i \in D |-> [j \in D |-> Bad(j)]][1] EXCEPT ![1] = 5] IN u[1] = 5"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((3, 3, 3)),
    },
    of_a_field => Case {
        body: r#"VARIABLES f, n
D == {1, 2}
Bad(i) == IF i = 2 THEN <<>>[1] ELSE i
BadF == [i \in D |-> Bad(i)]
Mk(s) == [i \in s |-> Bad(i)]
Init == f = [i \in D |-> 0] /\ n = 0
Next == n < 2 /\ n' = n + 1 /\ UNCHANGED f
Inv == [[a |-> Mk(D)].a EXCEPT ![1] = 5][1] = 5"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((3, 3, 3)),
    },
    two_levels_deep => Case {
        body: r#"VARIABLES f, n
D == {1, 2}
Bad(i) == IF i = 2 THEN <<>>[1] ELSE i
BadF == [i \in D |-> Bad(i)]
Mk(s) == [i \in s |-> Bad(i)]
Init == f = [i \in D |-> 0] /\ n = 0
Next == n < 2 /\ n' = n + 1 /\ UNCHANGED f
Inv == [[i \in D |-> [j \in D |-> Bad(j)]] EXCEPT ![1][1] = 5][1][1] = 5"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((3, 3, 3)),
    },
    beside_the_update => Case {
        body: r#"VARIABLES f, n
D == {1, 2}
Bad(i) == IF i = 2 THEN <<>>[1] ELSE i
BadF == [i \in D |-> Bad(i)]
Mk(s) == [i \in s |-> Bad(i)]
Init == f = [i \in D |-> 0] /\ n = 0
Next == n < 2 /\ n' = n + 1 /\ UNCHANGED f
Inv == [[i \in D |-> [j \in D |-> Bad(j)]] EXCEPT ![1][1] = 5][2][1] = 1"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((3, 3, 3)),
    },
}

crate::support::case_tests! {
    /// The same for keys of other kinds, and TLC's error where the value is no function, before it
    /// reads the new value
    updated_values, agrees;
    an_integer => Case {
        body: r#"VARIABLES f, n, s, d
CONSTANTS a, b
D == {1, 2}
Init == f = [i \in {"p","q"} |-> 0] /\ n = 0 /\ s = [i \in {{1},{2}} |-> 0] /\ d = 1
Next == n < 2 /\ n' = n + 1 /\ UNCHANGED <<f, s>> /\ d' = IF n = 0 THEN [i \in D |-> n] ELSE [p |-> n]
Str(x) == [i \in {"p","q"} |-> x]
Sets(x) == [i \in {{1},{2}} |-> x]
Mod(x) == [i \in {a, b} |-> x]
Bl(x) == [i \in BOOLEAN |-> x]
Tu(x) == [i \in {<<1,2>>,<<2,1>>} |-> x]
Pick(x, y) == IF n = 1 THEN x ELSE y
Inv == [n EXCEPT ![1] = 2] = 1"#,
        cfg: "CONSTANTS a = a b = b\nINVARIANT Inv",
        want: Want::Fails(75, "Inv", (1, 1, 1), &[r#"{"f":"[p |-> 0, q |-> 0]","n":"0","s":"({1} :> 0 @@ {2} :> 0)","d":"1"}"#]),
    },
    a_set => Case {
        body: r#"VARIABLES f, n, s, d
CONSTANTS a, b
D == {1, 2}
Init == f = [i \in {"p","q"} |-> 0] /\ n = 0 /\ s = [i \in {{1},{2}} |-> 0] /\ d = 1
Next == n < 2 /\ n' = n + 1 /\ UNCHANGED <<f, s>> /\ d' = IF n = 0 THEN [i \in D |-> n] ELSE [p |-> n]
Str(x) == [i \in {"p","q"} |-> x]
Sets(x) == [i \in {{1},{2}} |-> x]
Mod(x) == [i \in {a, b} |-> x]
Bl(x) == [i \in BOOLEAN |-> x]
Tu(x) == [i \in {<<1,2>>,<<2,1>>} |-> x]
Pick(x, y) == IF n = 1 THEN x ELSE y
Inv == [{1} EXCEPT ![1] = 2] = 1"#,
        cfg: "CONSTANTS a = a b = b\nINVARIANT Inv",
        want: Want::Fails(75, "Inv", (1, 1, 1), &[r#"{"f":"[p |-> 0, q |-> 0]","n":"0","s":"({1} :> 0 @@ {2} :> 0)","d":"1"}"#]),
    },
    part_of_a_record => Case {
        body: r#"VARIABLES f, n, s, d
CONSTANTS a, b
D == {1, 2}
Init == f = [i \in {"p","q"} |-> 0] /\ n = 0 /\ s = [i \in {{1},{2}} |-> 0] /\ d = 1
Next == n < 2 /\ n' = n + 1 /\ UNCHANGED <<f, s>> /\ d' = IF n = 0 THEN [i \in D |-> n] ELSE [p |-> n]
Str(x) == [i \in {"p","q"} |-> x]
Sets(x) == [i \in {{1},{2}} |-> x]
Mod(x) == [i \in {a, b} |-> x]
Bl(x) == [i \in BOOLEAN |-> x]
Tu(x) == [i \in {<<1,2>>,<<2,1>>} |-> x]
Pick(x, y) == IF n = 1 THEN x ELSE y
Inv == [[p |-> 1] EXCEPT !.p[1] = 2] = [p |-> 1]"#,
        cfg: "CONSTANTS a = a b = b\nINVARIANT Inv",
        want: Want::Fails(75, "Inv", (1, 1, 1), &[r#"{"f":"[p |-> 0, q |-> 0]","n":"0","s":"({1} :> 0 @@ {2} :> 0)","d":"1"}"#]),
    },
    part_of_a_tuple => Case {
        body: r#"VARIABLES f, n, s, d
CONSTANTS a, b
D == {1, 2}
Init == f = [i \in {"p","q"} |-> 0] /\ n = 0 /\ s = [i \in {{1},{2}} |-> 0] /\ d = 1
Next == n < 2 /\ n' = n + 1 /\ UNCHANGED <<f, s>> /\ d' = IF n = 0 THEN [i \in D |-> n] ELSE [p |-> n]
Str(x) == [i \in {"p","q"} |-> x]
Sets(x) == [i \in {{1},{2}} |-> x]
Mod(x) == [i \in {a, b} |-> x]
Bl(x) == [i \in BOOLEAN |-> x]
Tu(x) == [i \in {<<1,2>>,<<2,1>>} |-> x]
Pick(x, y) == IF n = 1 THEN x ELSE y
Inv == [<<1, {2}>> EXCEPT ![2][3] = 2] = <<1>>"#,
        cfg: "CONSTANTS a = a b = b\nINVARIANT Inv",
        want: Want::Fails(75, "Inv", (1, 1, 1), &[r#"{"f":"[p |-> 0, q |-> 0]","n":"0","s":"({1} :> 0 @@ {2} :> 0)","d":"1"}"#]),
    },
    after_a_failing_key => Case {
        body: r#"VARIABLES f, n, s, d
CONSTANTS a, b
D == {1, 2}
Init == f = [i \in {"p","q"} |-> 0] /\ n = 0 /\ s = [i \in {{1},{2}} |-> 0] /\ d = 1
Next == n < 2 /\ n' = n + 1 /\ UNCHANGED <<f, s>> /\ d' = IF n = 0 THEN [i \in D |-> n] ELSE [p |-> n]
Str(x) == [i \in {"p","q"} |-> x]
Sets(x) == [i \in {{1},{2}} |-> x]
Mod(x) == [i \in {a, b} |-> x]
Bl(x) == [i \in BOOLEAN |-> x]
Tu(x) == [i \in {<<1,2>>,<<2,1>>} |-> x]
Pick(x, y) == IF n = 1 THEN x ELSE y
Inv == [n EXCEPT ![<<>>[1]] = 2] = 1"#,
        cfg: "CONSTANTS a = a b = b\nINVARIANT Inv",
        want: Want::Fails(75, "Inv", (1, 1, 1), &[r#"{"f":"[p |-> 0, q |-> 0]","n":"0","s":"({1} :> 0 @@ {2} :> 0)","d":"1"}"#]),
    },
    before_a_failing_value => Case {
        body: r#"VARIABLES f, n, s, d
CONSTANTS a, b
D == {1, 2}
Init == f = [i \in {"p","q"} |-> 0] /\ n = 0 /\ s = [i \in {{1},{2}} |-> 0] /\ d = 1
Next == n < 2 /\ n' = n + 1 /\ UNCHANGED <<f, s>> /\ d' = IF n = 0 THEN [i \in D |-> n] ELSE [p |-> n]
Str(x) == [i \in {"p","q"} |-> x]
Sets(x) == [i \in {{1},{2}} |-> x]
Mod(x) == [i \in {a, b} |-> x]
Bl(x) == [i \in BOOLEAN |-> x]
Tu(x) == [i \in {<<1,2>>,<<2,1>>} |-> x]
Pick(x, y) == IF n = 1 THEN x ELSE y
Inv == [n EXCEPT ![1] = Assert(FALSE, "no")] = 1"#,
        cfg: "CONSTANTS a = a b = b\nINVARIANT Inv",
        want: Want::Fails(75, "Inv", (1, 1, 1), &[r#"{"f":"[p |-> 0, q |-> 0]","n":"0","s":"({1} :> 0 @@ {2} :> 0)","d":"1"}"#]),
    },
    a_model_value => Case {
        body: r#"VARIABLES f, n, s, d
CONSTANTS a, b
D == {1, 2}
Init == f = [i \in {"p","q"} |-> 0] /\ n = 0 /\ s = [i \in {{1},{2}} |-> 0] /\ d = 1
Next == n < 2 /\ n' = n + 1 /\ UNCHANGED <<f, s>> /\ d' = IF n = 0 THEN [i \in D |-> n] ELSE [p |-> n]
Str(x) == [i \in {"p","q"} |-> x]
Sets(x) == [i \in {{1},{2}} |-> x]
Mod(x) == [i \in {a, b} |-> x]
Bl(x) == [i \in BOOLEAN |-> x]
Tu(x) == [i \in {<<1,2>>,<<2,1>>} |-> x]
Pick(x, y) == IF n = 1 THEN x ELSE y
Inv == [a EXCEPT ![1] = 2] = 1"#,
        cfg: "CONSTANTS a = a b = b\nINVARIANT Inv",
        want: Want::Fails(75, "Inv", (1, 1, 1), &[r#"{"f":"[p |-> 0, q |-> 0]","n":"0","s":"({1} :> 0 @@ {2} :> 0)","d":"1"}"#]),
    },
    a_string_key => Case {
        body: r#"VARIABLES f, n, s, d
CONSTANTS a, b
D == {1, 2}
Init == f = [i \in {"p","q"} |-> 0] /\ n = 0 /\ s = [i \in {{1},{2}} |-> 0] /\ d = 1
Next == n < 2 /\ n' = n + 1 /\ UNCHANGED <<f, s>> /\ d' = IF n = 0 THEN [i \in D |-> n] ELSE [p |-> n]
Str(x) == [i \in {"p","q"} |-> x]
Sets(x) == [i \in {{1},{2}} |-> x]
Mod(x) == [i \in {a, b} |-> x]
Bl(x) == [i \in BOOLEAN |-> x]
Tu(x) == [i \in {<<1,2>>,<<2,1>>} |-> x]
Pick(x, y) == IF n = 1 THEN x ELSE y
Inv == [Pick(f, Str(n)) EXCEPT !["p"] = 7]["p"] = 7"#,
        cfg: "CONSTANTS a = a b = b\nINVARIANT Inv",
        want: Want::Passes((3, 3, 3)),
    },
    a_field => Case {
        body: r#"VARIABLES f, n, s, d
CONSTANTS a, b
D == {1, 2}
Init == f = [i \in {"p","q"} |-> 0] /\ n = 0 /\ s = [i \in {{1},{2}} |-> 0] /\ d = 1
Next == n < 2 /\ n' = n + 1 /\ UNCHANGED <<f, s>> /\ d' = IF n = 0 THEN [i \in D |-> n] ELSE [p |-> n]
Str(x) == [i \in {"p","q"} |-> x]
Sets(x) == [i \in {{1},{2}} |-> x]
Mod(x) == [i \in {a, b} |-> x]
Bl(x) == [i \in BOOLEAN |-> x]
Tu(x) == [i \in {<<1,2>>,<<2,1>>} |-> x]
Pick(x, y) == IF n = 1 THEN x ELSE y
Inv == [Pick(f, Str(n)) EXCEPT !.p = 7].q < 7"#,
        cfg: "CONSTANTS a = a b = b\nINVARIANT Inv",
        want: Want::Passes((3, 3, 3)),
    },
    a_missing_key => Case {
        body: r#"VARIABLES f, n, s, d
CONSTANTS a, b
D == {1, 2}
Init == f = [i \in {"p","q"} |-> 0] /\ n = 0 /\ s = [i \in {{1},{2}} |-> 0] /\ d = 1
Next == n < 2 /\ n' = n + 1 /\ UNCHANGED <<f, s>> /\ d' = IF n = 0 THEN [i \in D |-> n] ELSE [p |-> n]
Str(x) == [i \in {"p","q"} |-> x]
Sets(x) == [i \in {{1},{2}} |-> x]
Mod(x) == [i \in {a, b} |-> x]
Bl(x) == [i \in BOOLEAN |-> x]
Tu(x) == [i \in {<<1,2>>,<<2,1>>} |-> x]
Pick(x, y) == IF n = 1 THEN x ELSE y
Inv == [Pick(f, Str(n)) EXCEPT ![IF n = 1 THEN "p" ELSE "z"] = 7]["q"] < 7"#,
        cfg: "CONSTANTS a = a b = b\nINVARIANT Inv",
        want: Want::Passes((3, 3, 3)),
    },
    a_record_or_a_function => Case {
        body: r#"VARIABLES f, n, s, d
CONSTANTS a, b
D == {1, 2}
Init == f = [i \in {"p","q"} |-> 0] /\ n = 0 /\ s = [i \in {{1},{2}} |-> 0] /\ d = 1
Next == n < 2 /\ n' = n + 1 /\ UNCHANGED <<f, s>> /\ d' = IF n = 0 THEN [i \in D |-> n] ELSE [p |-> n]
Str(x) == [i \in {"p","q"} |-> x]
Sets(x) == [i \in {{1},{2}} |-> x]
Mod(x) == [i \in {a, b} |-> x]
Bl(x) == [i \in BOOLEAN |-> x]
Tu(x) == [i \in {<<1,2>>,<<2,1>>} |-> x]
Pick(x, y) == IF n = 1 THEN x ELSE y
Inv == [Pick([p |-> 3, q |-> 4], Str(n)) EXCEPT !["p"] = @ + 7]["p"] > 6"#,
        cfg: "CONSTANTS a = a b = b\nINVARIANT Inv",
        want: Want::Passes((3, 3, 3)),
    },
    a_set_key => Case {
        body: r#"VARIABLES f, n, s, d
CONSTANTS a, b
D == {1, 2}
Init == f = [i \in {"p","q"} |-> 0] /\ n = 0 /\ s = [i \in {{1},{2}} |-> 0] /\ d = 1
Next == n < 2 /\ n' = n + 1 /\ UNCHANGED <<f, s>> /\ d' = IF n = 0 THEN [i \in D |-> n] ELSE [p |-> n]
Str(x) == [i \in {"p","q"} |-> x]
Sets(x) == [i \in {{1},{2}} |-> x]
Mod(x) == [i \in {a, b} |-> x]
Bl(x) == [i \in BOOLEAN |-> x]
Tu(x) == [i \in {<<1,2>>,<<2,1>>} |-> x]
Pick(x, y) == IF n = 1 THEN x ELSE y
Inv == [Pick(s, Sets(n)) EXCEPT ![{n}] = 7][{2}] \in 0..7"#,
        cfg: "CONSTANTS a = a b = b\nINVARIANT Inv",
        want: Want::Passes((3, 3, 3)),
    },
    a_model_key => Case {
        body: r#"VARIABLES f, n, s, d
CONSTANTS a, b
D == {1, 2}
Init == f = [i \in {"p","q"} |-> 0] /\ n = 0 /\ s = [i \in {{1},{2}} |-> 0] /\ d = 1
Next == n < 2 /\ n' = n + 1 /\ UNCHANGED <<f, s>> /\ d' = IF n = 0 THEN [i \in D |-> n] ELSE [p |-> n]
Str(x) == [i \in {"p","q"} |-> x]
Sets(x) == [i \in {{1},{2}} |-> x]
Mod(x) == [i \in {a, b} |-> x]
Bl(x) == [i \in BOOLEAN |-> x]
Tu(x) == [i \in {<<1,2>>,<<2,1>>} |-> x]
Pick(x, y) == IF n = 1 THEN x ELSE y
Inv == [Pick(Mod(1), [Mod(n) EXCEPT ![a] = 3]) EXCEPT ![b] = 7][b] = 7"#,
        cfg: "CONSTANTS a = a b = b\nINVARIANT Inv",
        want: Want::Passes((3, 3, 3)),
    },
    a_boolean_key => Case {
        body: r#"VARIABLES f, n, s, d
CONSTANTS a, b
D == {1, 2}
Init == f = [i \in {"p","q"} |-> 0] /\ n = 0 /\ s = [i \in {{1},{2}} |-> 0] /\ d = 1
Next == n < 2 /\ n' = n + 1 /\ UNCHANGED <<f, s>> /\ d' = IF n = 0 THEN [i \in D |-> n] ELSE [p |-> n]
Str(x) == [i \in {"p","q"} |-> x]
Sets(x) == [i \in {{1},{2}} |-> x]
Mod(x) == [i \in {a, b} |-> x]
Bl(x) == [i \in BOOLEAN |-> x]
Tu(x) == [i \in {<<1,2>>,<<2,1>>} |-> x]
Pick(x, y) == IF n = 1 THEN x ELSE y
Inv == [Pick([x \in BOOLEAN |-> 1], [Bl(n) EXCEPT ![TRUE] = 3]) EXCEPT ![n = 1] = 7][n = 1] = 7"#,
        cfg: "CONSTANTS a = a b = b\nINVARIANT Inv",
        want: Want::Passes((3, 3, 3)),
    },
    a_tuple_key => Case {
        body: r#"VARIABLES f, n, s, d
CONSTANTS a, b
D == {1, 2}
Init == f = [i \in {"p","q"} |-> 0] /\ n = 0 /\ s = [i \in {{1},{2}} |-> 0] /\ d = 1
Next == n < 2 /\ n' = n + 1 /\ UNCHANGED <<f, s>> /\ d' = IF n = 0 THEN [i \in D |-> n] ELSE [p |-> n]
Str(x) == [i \in {"p","q"} |-> x]
Sets(x) == [i \in {{1},{2}} |-> x]
Mod(x) == [i \in {a, b} |-> x]
Bl(x) == [i \in BOOLEAN |-> x]
Tu(x) == [i \in {<<1,2>>,<<2,1>>} |-> x]
Pick(x, y) == IF n = 1 THEN x ELSE y
Inv == [Pick(Tu(1), [Tu(n) EXCEPT ![<<1,2>>] = 3]) EXCEPT ![<<2,1>>] = 7][2,1] = 7"#,
        cfg: "CONSTANTS a = a b = b\nINVARIANT Inv",
        want: Want::Passes((3, 3, 3)),
    },
    an_integer_key => Case {
        body: r#"VARIABLES f, n, s, d
CONSTANTS a, b
D == {1, 2}
Init == f = [i \in {"p","q"} |-> 0] /\ n = 0 /\ s = [i \in {{1},{2}} |-> 0] /\ d = 1
Next == n < 2 /\ n' = n + 1 /\ UNCHANGED <<f, s>> /\ d' = IF n = 0 THEN [i \in D |-> n] ELSE [p |-> n]
Str(x) == [i \in {"p","q"} |-> x]
Sets(x) == [i \in {{1},{2}} |-> x]
Mod(x) == [i \in {a, b} |-> x]
Bl(x) == [i \in BOOLEAN |-> x]
Tu(x) == [i \in {<<1,2>>,<<2,1>>} |-> x]
Pick(x, y) == IF n = 1 THEN x ELSE y
Inv == [[i \in {"p"} |-> [j \in {4, 7} |-> j]].p EXCEPT ![n + 4] = 9][7] = 7"#,
        cfg: "CONSTANTS a = a b = b\nINVARIANT Inv",
        want: Want::Passes((3, 3, 3)),
    },
}

crate::support::case_tests! {
    /// A field or DOMAIN of a value that is no function is TLC's error
    parts_of_non_functions, agrees;
    a_field_of_an_integer => Case {
        body: r#"VARIABLES d
Init == d \in {0, 1}
Next == UNCHANGED d
Inv == d.a = 1"#,
        cfg: "INVARIANT Inv",
        want: Want::Fails(75, "Inv", (1, 1, 1), &[r#"{"d":"0"}"#]),
    },
    a_field_of_a_set => Case {
        body: r#"VARIABLES d
Init == d \in {0, 1}
Next == UNCHANGED d
Inv == d = 0 \/ {d}.a = 1"#,
        cfg: "INVARIANT Inv",
        want: Want::Fails(75, "Inv", (2, 2, 1), &[r#"{"d":"1"}"#]),
    },
    a_field_of_a_model_value => Case {
        body: r#"CONSTANT m
VARIABLES d
Init == d \in {0, 1}
Next == UNCHANGED d
Inv == d = 0 \/ [a |-> m].a.b = d"#,
        cfg: "CONSTANT m = m\nINVARIANT Inv",
        want: Want::Fails(75, "Inv", (2, 2, 1), &[r#"{"d":"1"}"#]),
    },
    domain_of_an_integer => Case {
        body: r#"VARIABLES d
Init == d \in {0, 1}
Next == UNCHANGED d
Inv == d = 0 \/ DOMAIN d = {}"#,
        cfg: "INVARIANT Inv",
        want: Want::Fails(75, "Inv", (2, 2, 1), &[r#"{"d":"1"}"#]),
    },
    domain_of_a_set => Case {
        body: r#"VARIABLES d
Init == d \in {0, 1}
Next == UNCHANGED d
Inv == d = 0 \/ 1 \in DOMAIN {d}"#,
        cfg: "INVARIANT Inv",
        want: Want::Fails(75, "Inv", (2, 2, 1), &[r#"{"d":"1"}"#]),
    },
    never_reached => Case {
        body: r#"VARIABLES d
Init == d \in {0, 1}
Next == UNCHANGED d
Inv == (d = 2 /\ DOMAIN d = {}) \/ d < 5"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((2, 4, 1)),
    },
    a_field_in_an_assignment => Case {
        body: "VARIABLES d
Init == d = 0
Next == d' = d.a",
        cfg: "",
        want: Want::Stops(75, "next_evaluation", (1, 1, 1), &[r#"{"d":"0"}"#]),
    },
    domain_in_a_bound => Case {
        body: r#"VARIABLES d
Init == d = 0
Next == \E i \in DOMAIN d : d' = i"#,
        cfg: "",
        want: Want::Stops(75, "next_evaluation", (1, 1, 1), &[r#"{"d":"0"}"#]),
    },
}

crate::support::case_tests! {
    /// Whether a record of a form the run decides is in a record set. TLC tests no field of a record with\nmore or fewer, and stops at the first name or field that differs
    varying_records_in_record_sets, agrees;
    with_more_fields => Case {
        body: r#"VARIABLES s, n
Init == n = 0 /\ s = [k |-> "a", to |-> 1, n |-> 1, h |-> 1]
V(h) == CASE n = 0 -> [k |-> "a", to |-> 1, n |-> 1, h |-> h] [] n = 1 -> [k |-> "b", to |-> 1, h |-> h]
Next == n < 2 /\ n' = n + 1 /\ (s' = V(<<n>>) \/ s' = V(n))
Inv == s \in [k : {"b"}, to : {1}, h : {<<0>>, <<1>>}] \/ s.k = "a""#,
        cfg: "INVARIANT Inv",
        want: Want::Fails(76, "Inv", (5, 5, 3), &[r#"{"n":"0","s":"[n |-> 1, k |-> \"a\", to |-> 1, h |-> 1]"}"#, r#"{"n":"1","s":"[n |-> 1, k |-> \"a\", to |-> 1, h |-> <<0>>]"}"#, r#"{"n":"2","s":"[k |-> \"b\", to |-> 1, h |-> 1]"}"#]),
    },
    never_in => Case {
        body: r#"VARIABLES s, n
Init == n = 0 /\ s = [k |-> "a", to |-> 1, n |-> 1, h |-> 1]
V(h) == CASE n = 0 -> [k |-> "a", to |-> 1, n |-> 1, h |-> h] [] n = 1 -> [k |-> "b", to |-> 1, h |-> h]
Next == n < 2 /\ n' = n + 1 /\ (s' = V(<<n>>) \/ s' = V(n))
Inv == s.k = "a" => s \notin [k : {"b"}, to : {1}, h : {<<0>>, <<1>>}]"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((5, 7, 3)),
    },
    of_the_same_count => Case {
        body: r#"VARIABLES s, n
Init == n = 0 /\ s = [a |-> 1, b |-> 1]
V(h) == CASE n = 0 -> [a |-> 1, b |-> h] [] n = 1 -> [a |-> 1, c |-> h]
Next == n < 2 /\ n' = n + 1 /\ (s' = V(<<n>>) \/ s' = V(n))
Inv == s \in [a : {1}, b : {0, 1}] \/ s.a = 1"#,
        cfg: "INVARIANT Inv",
        want: Want::Fails(76, "Inv", (3, 2, 2), &[r#"{"n":"0","s":"[a |-> 1, b |-> 1]"}"#, r#"{"n":"1","s":"[a |-> 1, b |-> <<0>>]"}"#]),
    },
    after_a_field_that_differs => Case {
        body: r#"VARIABLES s, n
Init == n = 0 /\ s = [a |-> 1, b |-> 1]
V(h) == CASE n = 0 -> [a |-> 1, b |-> h] [] n = 1 -> [a |-> 1, c |-> h]
Next == n < 2 /\ n' = n + 1 /\ (s' = V(<<n>>) \/ s' = V(n))
Inv == s \in [a : {2}, b : {0, 1}] \/ s.a = 1"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((5, 7, 3)),
    },
    with_fewer_fields => Case {
        body: r#"VARIABLES s, n
Init == n = 0 /\ s = [h |-> 1, k |-> "a"]
V(h) == CASE n = 0 -> [h |-> h, k |-> "a"] [] n = 1 -> [h |-> h, m |-> 2, k |-> 1]
Next == n < 2 /\ n' = n + 1 /\ (s' = V(<<n>>) \/ s' = V(n))
Inv == (n = 2 /\ s \in [h : {<<0>>}, k : {"a"}]) \/ "h" \in DOMAIN s"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((5, 7, 3)),
    },
    a_sequence => Case {
        body: r#"VARIABLES s, n
Init == n = 0 /\ s = [h |-> 1, k |-> "a"]
V(h) == CASE n = 0 -> [h |-> h, k |-> "a"] [] n = 1 -> <<h, 2>>
Next == n < 2 /\ n' = n + 1 /\ (s' = V(<<n>>) \/ s' = V(n))
Inv == 1 \in DOMAIN s \/ s \notin [m : {<<0>>, <<7>>}, k : {"a"}]"#,
        cfg: "INVARIANT Inv",
        want: Want::Fails(75, "Inv", (1, 1, 1), &[r#"{"s":"[h |-> 1, k |-> \"a\"]","n":"0"}"#]),
    },
    before_the_name_that_differs => Case {
        body: r#"VARIABLES s, n
Init == n = 0 /\ s = [a |-> 1, b |-> 1]
V(h) == CASE n = 0 -> [a |-> 1, b |-> h] [] n = 1 -> [a |-> 1, c |-> h]
Next == n < 2 /\ n' = n + 1 /\ (s' = V(<<n>>) \/ s' = V(n))
Inv == n = 0 \/ s \in [a : {1}, d : {<<1>>}] \/ s.a = 1"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((5, 7, 3)),
    },
}

crate::support::case_tests! {
    /// The same where a set of such records is built a step at a time
    varying_records_in_a_union, agrees;
    included => Case {
        body: r#"VARIABLES hist, sent, on
Nodes == {1, 2}
Init == hist = << >> /\ sent = {} /\ on = FALSE
Next == \/ \E x \in Nodes : Len(hist) = 0 /\ hist' = Append(hist, x) /\ UNCHANGED <<sent, on>>
        \/ on' = ~on /\ UNCHANGED <<hist, sent>>
        \/ sent' = sent \cup ({[k |-> "a", to |-> b, n |-> n, h |-> hist[n]] : b \in Nodes, n \in 1..Len(hist)} \cup (IF on THEN {[k |-> "b", to |-> b, h |-> hist] : b \in Nodes} ELSE {})) /\ UNCHANGED <<hist, on>>
Inv == sent \subseteq [k : {"a"}, to : Nodes, n : 1..1, h : 1..2] \cup [k : {"b"}, to : Nodes, h : {<<>>, <<1>>, <<2>>}]"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((28, 65, 7)),
    },
    each_member => Case {
        body: r#"VARIABLES hist, sent, on
Nodes == {1, 2}
Init == hist = << >> /\ sent = {} /\ on = FALSE
Next == \/ \E x \in Nodes : Len(hist) = 0 /\ hist' = Append(hist, x) /\ UNCHANGED <<sent, on>>
        \/ on' = ~on /\ UNCHANGED <<hist, sent>>
        \/ sent' = sent \cup ({[k |-> "a", to |-> b, n |-> n, h |-> hist[n]] : b \in Nodes, n \in 1..Len(hist)} \cup (IF on THEN {[k |-> "b", to |-> b, h |-> hist] : b \in Nodes} ELSE {})) /\ UNCHANGED <<hist, on>>
Inv == \A r \in sent : r \in [k : {"b"}, to : Nodes, h : {<<>>, <<1>>, <<2>>}] \/ r.n = 1"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((28, 65, 7)),
    },
}

crate::support::case_tests! {
    /// A universal action whose bound the run decides and whose body assigns. TLC walks the first context\nas an action, and the others test what it assigned
    universal_actions, agrees;
    bound_if => Case {
        body: r#"VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Inv == ~ENABLED (\A i \in (IF x = 2 THEN {2, 3} ELSE {1, 2}) : x' = 2 /\ (IF i = 2 THEN FALSE ELSE IF i = 3 THEN <<TRUE>>[x + 5] ELSE TRUE))"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((3, 3, 3)),
    },
    bound_named => Case {
        body: r#"VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
D == IF x = 2 THEN {2, 3} ELSE {1, 2}
Inv == ~ENABLED (\A i \in D : x' = 2 /\ (IF i = 2 THEN FALSE ELSE IF i = 3 THEN <<TRUE>>[x + 5] ELSE TRUE))"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((3, 3, 3)),
    },
    bound_case => Case {
        body: r#"VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Inv == ~ENABLED (\A i \in (CASE x = 2 -> {2, 3} [] OTHER -> {1, 2}) : x' = 2 /\ (IF i = 2 THEN FALSE ELSE IF i = 3 THEN <<TRUE>>[x + 5] ELSE TRUE))"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((3, 3, 3)),
    },
    bound_let => Case {
        body: r#"VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Inv == ~ENABLED (\A i \in (LET y == x + 0 IN IF y = 2 THEN {2, 3} ELSE {1, 2}) : x' = 2 /\ (IF i = 2 THEN FALSE ELSE IF i = 3 THEN <<TRUE>>[x + 5] ELSE TRUE))"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((3, 3, 3)),
    },
    listed => Case {
        body: r#"VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Inv == ENABLED (\A i \in {1, x + 1} : x' = 2)"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((3, 3, 3)),
    },
    maybe_empty => Case {
        body: r#"VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Inv == ENABLED (\A i \in (IF x = 2 THEN {} ELSE {1, 2}) : x' = 2) \/ x = 2"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((3, 3, 3)),
    },
    no_set => Case {
        body: r#"VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Inv == ENABLED (\A i \in (IF x = 2 THEN 5 ELSE {1, 2}) : x' = 2)"#,
        cfg: "INVARIANT Inv",
        want: Want::Fails(76, "Inv", (3, 3, 3), &[r#"{"x":"0"}"#, r#"{"x":"1"}"#, r#"{"x":"2"}"#]),
    },
    two_bounds => Case {
        body: r#"VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Inv == ENABLED (\A i \in (IF x = 2 THEN {1, 2} ELSE {3}), j \in {1, 2} : x' = 2)"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((3, 3, 3)),
    },
    intersection => Case {
        body: r#"VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Inv == ENABLED (\A i \in ({1, 2} \cap {x, 2}) : x' = 2)"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((3, 3, 3)),
    },
    next_if => Case {
        body: r#"VARIABLE x
Init == x = 0
Inv == x < 9
Next == x < 4 /\ \A i \in (IF x = 2 THEN {1, 2} ELSE {3}) : x' = x + 1"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((5, 5, 5)),
    },
    each_adds => Case {
        body: r#"VARIABLE x
Init == x = 0
Inv == x < 9
Next == x < 4 /\ \A i \in (IF x = 2 THEN {1, 2} ELSE {3}) : x' = x + i"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((3, 3, 3)),
    },
    under_exists => Case {
        body: r#"VARIABLE x
Init == x = 0
Inv == x < 9
Next == x < 4 /\ \E j \in 0..1 : \A i \in (IF j = 1 THEN {1, 2} ELSE {3}) : x' = x + j"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((5, 9, 5)),
    },
    interval => Case {
        body: r#"VARIABLE x
Init == x = 0
Next == x < 3 /\ \A i \in x..2 : x' = x + 1 /\ i < 5
Inv == x < 9"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((4, 4, 4)),
    },
    interval_fails => Case {
        body: r#"VARIABLE x
Init == x = 0
Next == x < 3 /\ \A i \in x..2 : x' = x + 1 /\ (IF i = 2 THEN x < 2 ELSE IF i = 1 /\ x = 0 THEN <<1>>[2] = 1 ELSE TRUE)
Inv == x < 9"#,
        cfg: "INVARIANT Inv",
        want: Want::Stops(75, "next_evaluation", (1, 1, 1), &[r#"{"x":"0"}"#]),
    },
    two_paths => Case {
        body: r#"VARIABLE x
Init == x = 0
Next == x < 3 /\ \A i \in {x, x + 1, x + 2} : (x' = x + 1 \/ x' = x + 2) /\ i < 9
Inv == x < 9"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((5, 7, 3)),
    },
    two_bounds_two_paths => Case {
        body: r#"VARIABLE x
Init == x = 0
Next == x < 3 /\ \A i \in {x, x + 1}, j \in {x, 2} : (x' = x + 1 \/ x' = x + 2)
Inv == x < 9"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((5, 7, 3)),
    },
    rest_fails => Case {
        body: r#"VARIABLE x
Init == x = 0
Next == x < 3 /\ \A i \in {x, x + 1} : x' = x + 1 /\ (IF i = x + 1 THEN <<1>>[2] = 1 ELSE TRUE)
Inv == x < 9"#,
        cfg: "INVARIANT Inv",
        want: Want::Stops(75, "next_evaluation", (1, 1, 1), &[r#"{"x":"0"}"#]),
    },
    stored_sequences => Case {
        body: r#"VARIABLES x, y
Init == x = 0 /\ y = {<<1>>, <<2>>}
Next == x < 3 /\ (\A i \in y : x' = x + i[1]) /\ y' = {<<1>>, <<x>>}
Inv == x < 9"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((1, 1, 1)),
    },
    stored_strings => Case {
        body: r#"VARIABLES x, y
Init == x = 0 /\ y = {"b", "a"}
Next == x < 3 /\ (\A i \in y : x' = x + 1 /\ i \in {"a", "b"}) /\ y' = (IF x = 1 THEN {"a"} ELSE {"b"})
Inv == x < 9"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((4, 4, 4)),
    },
    both_variables => Case {
        body: r#"VARIABLES x, y
Init == x = 0 /\ y = [n \in {1, 2} |-> n]
Next == x < 3 /\ (\A i \in DOMAIN y : x' = x + 1 /\ y' = [y EXCEPT ![1] = 5])
Inv == x < 9"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((4, 4, 4)),
    },
}

crate::support::case_tests! {
    /// The same over a tuple bound, whose members TLC takes apart before it walks the first context
    universal_actions_over_tuples, agrees;
    stored_pairs => Case {
        body: r#"VARIABLES x, y
Inv == x < 9
Init == x = 0 /\ y = {<<1, 2>>}
Next == x < 3 /\ (\A <<a, b>> \in y : x' = x + a /\ b = 2) /\ y' = {<<1, 2>>, <<2, x>>}"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((2, 2, 2)),
    },
    another_length => Case {
        body: r#"VARIABLES x, y
Inv == x < 9
Init == x = 0 /\ y = {<<1, 2>>}
Next == x < 3 /\ (\A <<a, b>> \in y : x' = x + 1 /\ b < 9) /\ y' = (IF x = 1 THEN {<<1, 2, 3>>, <<1, 1, 1>>} ELSE {<<1, 2>>, <<2, x>>})"#,
        cfg: "INVARIANT Inv",
        want: Want::Stops(75, "next_evaluation", (3, 3, 3), &[r#"{"x":"0","y":"{<<1, 2>>}"}"#, r#"{"x":"1","y":"{<<1, 2>>, <<2, 0>>}"}"#, r#"{"x":"2","y":"{<<1, 1, 1>>, <<1, 2, 3>>}"}"#]),
    },
    and_a_second_bound => Case {
        body: r#"VARIABLES x, y
Inv == x < 9
Init == x = 0 /\ y = {<<1, 2>>}
Next == x < 3 /\ (\A <<a, b>> \in y, c \in {x, 1} : x' = x + 1 /\ b < 9) /\ y' = {<<1, 2>>, <<2, x>>}"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((4, 4, 4)),
    },
    nested => Case {
        body: r#"VARIABLES x, y
Inv == x < 9
Init == x = 0 /\ y = {1, 2}
Next == x < 3 /\ (\A a \in y : \A b \in y : x' = x + 1 /\ a + b < 9) /\ y' = {x}"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((4, 4, 4)),
    },
    over_a_primed_set => Case {
        body: r#"VARIABLES x, y
Inv == x < 9
Init == x = 0 /\ y = {1, 2}
Next == x < 3 /\ y' = {x, 1} /\ (\A a \in y' : x' = x + 1 /\ a < 9)"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((4, 4, 4)),
    },
    chooses => Case {
        body: r#"VARIABLES x, y
Inv == x < 9
Init == x = 0 /\ y = {1, 2}
Next == x < 3 /\ (\A a \in y : x' \in {x + 1, x + 2} /\ a < 9) /\ y' = {x}"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((7, 9, 3)),
    },
    rest_reads_past_the_end => Case {
        body: r#"VARIABLES x, y
Inv == x < 9
Init == x = 0 /\ y = {1}
Next == x < 3 /\ (\A a \in y : x' = x + 1 /\ (a = 2 => <<1>>[a] = 1)) /\ y' = (IF x = 0 THEN {1, 2} ELSE {0, 1, 2})"#,
        cfg: "INVARIANT Inv",
        want: Want::Stops(75, "next_evaluation", (2, 2, 2), &[r#"{"x":"0","y":"{1}"}"#, r#"{"x":"1","y":"{1, 2}"}"#]),
    },
}

crate::support::case_tests! {
    /// The order of the contexts: TLC walks the first, then the last to the second. The first that fails or is false on that way decides
    universal_action_order, agrees;
    false_before_error => Case {
        body: r#"VARIABLES x, y
Inv == x < 9
Init == x = 0 /\ y = {1, 2, 3}
Next == x < 3 /\ x' = x + 1 /\ y' = y /\ (\A i \in y : (IF i = 2 THEN FALSE ELSE IF i = 3 THEN <<1>>[x + 5] = 1 ELSE TRUE))"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((1, 1, 1)),
    },
    error_before_false => Case {
        body: r#"VARIABLES x, y
Inv == x < 9
Init == x = 0 /\ y = {1, 2, 3}
Next == x < 3 /\ x' = x + 1 /\ y' = y /\ (\A i \in y : (IF i = 3 THEN FALSE ELSE IF i = 2 THEN <<1>>[x + 5] = 1 ELSE TRUE))"#,
        cfg: "INVARIANT Inv",
        want: Want::Stops(75, "next_evaluation", (1, 1, 1), &[r#"{"x":"0","y":"{1, 2, 3}"}"#]),
    },
    first_false => Case {
        body: r#"VARIABLES x, y
Inv == x < 9
Init == x = 0 /\ y = {1, 2, 3}
Next == x < 3 /\ x' = x + 1 /\ y' = y /\ (\A i \in y : (IF i = 1 THEN FALSE ELSE IF i = 3 THEN <<1>>[x + 5] = 1 ELSE TRUE))"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((1, 1, 1)),
    },
    first_fails => Case {
        body: r#"VARIABLES x, y
Inv == x < 9
Init == x = 0 /\ y = {1, 2, 3}
Next == x < 3 /\ x' = x + 1 /\ y' = y /\ (\A i \in y : (IF i = 3 THEN FALSE ELSE IF i = 1 THEN <<1>>[x + 5] = 1 ELSE TRUE))"#,
        cfg: "INVARIANT Inv",
        want: Want::Stops(75, "next_evaluation", (1, 1, 1), &[r#"{"x":"0","y":"{1, 2, 3}"}"#]),
    },
    interval => Case {
        body: r#"VARIABLES x, y
Inv == x < 9
Init == x = 0 /\ y = 3
Next == x < 3 /\ x' = x + 1 /\ y' = y /\ (\A i \in 1..y : (IF i = 2 THEN FALSE ELSE IF i = 3 THEN <<1>>[x + 5] = 1 ELSE TRUE))"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((1, 1, 1)),
    },
    interval_error => Case {
        body: r#"VARIABLES x, y
Inv == x < 9
Init == x = 0 /\ y = 3
Next == x < 3 /\ x' = x + 1 /\ y' = y /\ (\A i \in 1..y : (IF i = 3 THEN FALSE ELSE IF i = 2 THEN <<1>>[x + 5] = 1 ELSE TRUE))"#,
        cfg: "INVARIANT Inv",
        want: Want::Stops(75, "next_evaluation", (1, 1, 1), &[r#"{"x":"0","y":"3"}"#]),
    },
    interval_from_a_variable => Case {
        body: r#"VARIABLES x, y
Inv == x < 9
Init == x = 0 /\ y = 1
Next == x < 3 /\ x' = x + 1 /\ y' = y /\ (\A i \in y..3 : (IF i = 2 THEN FALSE ELSE IF i = 3 THEN <<1>>[x + 5] = 1 ELSE TRUE))"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((1, 1, 1)),
    },
    strings => Case {
        body: r#"VARIABLES x, y
Inv == x < 9
Init == x = 0 /\ y = {"a", "b", "c"}
Next == x < 3 /\ x' = x + 1 /\ y' = y /\ (\A i \in y : (IF i = "b" THEN FALSE ELSE IF i = "c" THEN <<1>>[x + 5] = 1 ELSE TRUE))"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((1, 1, 1)),
    },
    strings_error => Case {
        body: r#"VARIABLES x, y
Inv == x < 9
Init == x = 0 /\ y = {"a", "b", "c"}
Next == x < 3 /\ x' = x + 1 /\ y' = y /\ (\A i \in y : (IF i = "c" THEN FALSE ELSE IF i = "b" THEN <<1>>[x + 5] = 1 ELSE TRUE))"#,
        cfg: "INVARIANT Inv",
        want: Want::Stops(75, "next_evaluation", (1, 1, 1), &[r#"{"x":"0","y":"{\"a\", \"b\", \"c\"}"}"#]),
    },
    sequences => Case {
        body: r#"VARIABLES x, y
Inv == x < 9
Init == x = 0 /\ y = {<<1>>, <<2>>, <<3>>}
Next == x < 3 /\ x' = x + 1 /\ y' = y /\ (\A i \in y : (IF i = <<2>> THEN FALSE ELSE IF i = <<3>> THEN <<1>>[x + 5] = 1 ELSE TRUE))"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((1, 1, 1)),
    },
    sequences_error => Case {
        body: r#"VARIABLES x, y
Inv == x < 9
Init == x = 0 /\ y = {<<1>>, <<2>>, <<3>>}
Next == x < 3 /\ x' = x + 1 /\ y' = y /\ (\A i \in y : (IF i = <<3>> THEN FALSE ELSE IF i = <<2>> THEN <<1>>[x + 5] = 1 ELSE TRUE))"#,
        cfg: "INVARIANT Inv",
        want: Want::Stops(75, "next_evaluation", (1, 1, 1), &[r#"{"x":"0","y":"{<<1>>, <<2>>, <<3>>}"}"#]),
    },
    over_words => Case {
        body: r#"VARIABLES x, y
Inv == x < 9
Init == x = 0 /\ y = {1, 30, 70, 90, 130, 200}
Next == x < 3 /\ x' = x + 1 /\ y' = y /\ (\A i \in y : (IF i = 90 THEN FALSE ELSE IF i = 130 THEN <<1>>[x + 5] = 1 ELSE TRUE))"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((1, 1, 1)),
    },
    over_words_error => Case {
        body: r#"VARIABLES x, y
Inv == x < 9
Init == x = 0 /\ y = {1, 30, 70, 90, 130, 200}
Next == x < 3 /\ x' = x + 1 /\ y' = y /\ (\A i \in y : (IF i = 130 THEN FALSE ELSE IF i = 90 THEN <<1>>[x + 5] = 1 ELSE TRUE))"#,
        cfg: "INVARIANT Inv",
        want: Want::Stops(75, "next_evaluation", (1, 1, 1), &[r#"{"x":"0","y":"{1, 30, 70, 90, 130, 200}"}"#]),
    },
    one_word => Case {
        body: r#"VARIABLES x, y
Inv == x < 9
Init == x = 0 /\ y = {1, 30, 70, 90, 130, 200}
Next == x < 3 /\ x' = x + 1 /\ y' = y /\ (\A i \in y : (IF i = 30 THEN FALSE ELSE IF i = 70 THEN <<1>>[x + 5] = 1 ELSE TRUE))"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((1, 1, 1)),
    },
    sets => Case {
        body: r#"VARIABLES x, y
Inv == x < 9
Init == x = 0 /\ y = {{1}, {2}, {1, 2}}
Next == x < 3 /\ x' = x + 1 /\ y' = y /\ (\A i \in y : (IF i = {2} THEN FALSE ELSE IF i = {1, 2} THEN <<1>>[x + 5] = 1 ELSE TRUE))"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((1, 1, 1)),
    },
    sets_error => Case {
        body: r#"VARIABLES x, y
Inv == x < 9
Init == x = 0 /\ y = {{1}, {2}, {1, 2}}
Next == x < 3 /\ x' = x + 1 /\ y' = y /\ (\A i \in y : (IF i = {1, 2} THEN FALSE ELSE IF i = {2} THEN <<1>>[x + 5] = 1 ELSE TRUE))"#,
        cfg: "INVARIANT Inv",
        want: Want::Stops(75, "next_evaluation", (1, 1, 1), &[r#"{"x":"0","y":"{{1}, {2}, {1, 2}}"}"#]),
    },
    two_bounds => Case {
        body: r#"VARIABLES x, y
Inv == x < 9
Init == x = 0 /\ y = {1, 2}
Next == x < 3 /\ UNCHANGED y /\ x' = x + 1 /\ (\A i \in y, j \in y : (IF i = 1 /\ j = 2 THEN FALSE ELSE IF i = 2 /\ j = 1 THEN <<1>>[x + 5] = 1 ELSE TRUE))"#,
        cfg: "INVARIANT Inv",
        want: Want::Stops(75, "next_evaluation", (1, 1, 1), &[r#"{"x":"0","y":"{1, 2}"}"#]),
    },
    two_bounds_error => Case {
        body: r#"VARIABLES x, y
Inv == x < 9
Init == x = 0 /\ y = {1, 2}
Next == x < 3 /\ UNCHANGED y /\ x' = x + 1 /\ (\A i \in y, j \in y : (IF i = 2 /\ j = 1 THEN FALSE ELSE IF i = 1 /\ j = 2 THEN <<1>>[x + 5] = 1 ELSE TRUE))"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((1, 1, 1)),
    },
    after_an_assigning_one => Case {
        body: r#"VARIABLES x, y
Inv == x < 9
Init == x = 0 /\ y = {1, 2, 3}
Next == x < 3 /\ (\A k \in y : x' = x + 1) /\ y' = y /\ (\A i \in (y \cup {5}) : (IF i = 2 THEN FALSE ELSE IF i = 5 THEN <<1>>[x + 5] = 1 ELSE TRUE))"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((1, 1, 1)),
    },
    many_paths => Case {
        body: r#"VARIABLES x, y
Inv == x < 9
Init == x = 0 /\ y = {1, 2, 3}
Next == x < 3 /\ UNCHANGED y /\ x' = x + 1 /\ (\A i \in y : (i < 3 \/ i < 2 \/ i = 3) /\ (i = 2 \/ <<1, 2, 3>>[i] = i))"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((4, 4, 4)),
    },
    growing => Case {
        body: r#"VARIABLES x, y
Inv == x < 9
Init == x = 0 /\ y = {}
Next == x < 3 /\ y' = y \cup {x} /\ x' = x + 1 /\ (\A i \in y : <<1, 2, 3>>[i + 1] = i + 1)"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((4, 4, 4)),
    },
    pairs => Case {
        body: r#"VARIABLES x, y
Inv == x < 9
Init == x = 0 /\ y = {<<1, 2>>, <<3, 4>>}
Next == x < 3 /\ UNCHANGED y /\ x' = x + 1 /\ (\A <<a, b>> \in y : IF a = 1 THEN FALSE ELSE <<1>>[b] = 1)"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((1, 1, 1)),
    },
    negative => Case {
        body: r#"VARIABLES x, y
Inv == x < 9
Init == x = 0 /\ y = -3
Next == x < 3 /\ UNCHANGED y /\ x' = x + 1 /\ (\A i \in y..x : IF i = -2 THEN FALSE ELSE IF i = 0 THEN <<1>>[i] = 1 ELSE TRUE)"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((1, 1, 1)),
    },
    enabled => Case {
        body: r#"VARIABLES x, y
Inv == x < 9
Init == x = 0 /\ y = {1, 2, 3}
A == x' = x + 1 /\ (\A i \in y : IF i = 2 THEN FALSE ELSE IF i = 3 THEN <<1>>[x + 5] = 1 ELSE TRUE)
Next == x < 3 /\ UNCHANGED y /\ (IF ENABLED A THEN x' = 1 ELSE x' = 2)"#,
        cfg: "INVARIANT Inv",
        want: Want::Stops(75, "next_evaluation", (1, 1, 1), &[r#"{"x":"0","y":"{1, 2, 3}"}"#]),
    },
    enabled_false => Case {
        body: r#"VARIABLES x, y
Inv == x < 9
Init == x = 0 /\ y = {1, 2, 3}
A == x' = x + 1 /\ (\A i \in y : IF i = 3 THEN FALSE ELSE IF i = 2 THEN <<1>>[x + 5] = 1 ELSE TRUE)
Next == x < 3 /\ UNCHANGED y /\ (IF ENABLED A THEN x' = 1 ELSE x' = 2)"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((2, 3, 2)),
    },
}

crate::support::case_tests! {
    /// The same where the set is joined from a stored one
    universal_guard_order, agrees;
    plain => Case {
        body: r#"VARIABLES x, y
Init == x = 0 /\ y = {1}
Next == x < 3 /\ x' = x + 1 /\ (\A a \in (y \cup {2}) : a < 9 /\ <<1, 2>>[a] # 7) /\ y' = {1, 3}
Inv == x < 9"#,
        cfg: "INVARIANT Inv",
        want: Want::Stops(75, "next_evaluation", (2, 2, 2), &[r#"{"x":"0","y":"{1}"}"#, r#"{"x":"1","y":"{1, 3}"}"#]),
    },
    two_paths => Case {
        body: r#"VARIABLES x, y
Init == x = 0 /\ y = {1}
Next == x < 3 /\ x' = x + 1 /\ (\A a \in (y \cup {2}) : (a < 9 \/ a < 8) /\ <<1, 2>>[a] # 7 /\ x' < 9) /\ y' = {1, 3}
Inv == x < 9"#,
        cfg: "INVARIANT Inv",
        want: Want::Stops(75, "next_evaluation", (2, 5, 2), &[r#"{"x":"0","y":"{1}"}"#, r#"{"x":"1","y":"{1, 3}"}"#]),
    },
    false_hides_nothing => Case {
        body: r#"VARIABLES x, y
Init == x = 0 /\ y = {1}
Next == x < 3 /\ x' = x + 1 /\ (\A a \in (y \cup {2}) : IF a = 2 /\ x = 1 THEN FALSE ELSE <<1, 2>>[a] # 7 /\ x' < 9) /\ y' = {1, 3}
Inv == x < 9"#,
        cfg: "INVARIANT Inv",
        want: Want::Stops(75, "next_evaluation", (2, 2, 2), &[r#"{"x":"0","y":"{1}"}"#, r#"{"x":"1","y":"{1, 3}"}"#]),
    },
}

crate::support::case_tests! {
    /// A body with several paths: TLC goes down the first path of every context before it takes up\nanother, so an error on a later one may never show
    universal_actions_with_many_paths, agrees;
    enabled_past_the_error => Case {
        body: r#"VARIABLES x, y
Inv == x < 9
Init == x = 0 /\ y = {1, 2, 3}
A == \A i \in y : x < 9 /\ (i < 9 \/ <<1>>[i + 5] = 1)
Next == x < 3 /\ UNCHANGED y /\ (IF ENABLED A THEN x' = x + 1 ELSE x' = x)"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((4, 4, 4)),
    },
    guard_past_the_error => Case {
        body: r#"VARIABLES x, y
Inv == x < 9
Init == x = 0 /\ y = {1, 2, 3}
Next == x < 3 /\ UNCHANGED y /\ x' = x + 1 /\ (\A i \in y : (i < 9 \/ <<1>>[i + 5] = 1))"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((4, 4, 4)),
    },
    only_the_first_errs => Case {
        body: r#"VARIABLES x, y
Inv == x < 9
Init == x = 0 /\ y = {1, 2, 3}
Next == x < 3 /\ UNCHANGED y /\ x' = x + 1 /\ (\A i \in y : (i < 3 \/ i < 4) /\ (IF i = 1 THEN <<1>>[i + 5] = 1 ELSE FALSE))"#,
        cfg: "INVARIANT Inv",
        want: Want::Stops(75, "next_evaluation", (1, 1, 1), &[r#"{"x":"0","y":"{1, 2, 3}"}"#]),
    },
    second_errs => Case {
        body: r#"VARIABLES x, y
Inv == x < 9
Init == x = 0 /\ y = {1, 2, 3}
Next == x < 3 /\ UNCHANGED y /\ x' = x + 1 /\ (\A i \in y : (i < 3 \/ i < 4) /\ (IF i = 2 THEN <<1>>[i + 5] = 1 ELSE TRUE))"#,
        cfg: "INVARIANT Inv",
        want: Want::Stops(75, "next_evaluation", (1, 1, 1), &[r#"{"x":"0","y":"{1, 2, 3}"}"#]),
    },
    error_hidden_by_no_later_false => Case {
        body: r#"VARIABLES x, y
Inv == x < 9
Init == x = 0 /\ y = {1, 2, 3}
Next == x < 3 /\ UNCHANGED y /\ x' = x + 1 /\ (\A i \in y : (i < 3 \/ i < 4) /\ (IF i = 2 THEN <<1>>[i + 5] = 1 ELSE i # 3))"#,
        cfg: "INVARIANT Inv",
        want: Want::Stops(75, "next_evaluation", (1, 1, 1), &[r#"{"x":"0","y":"{1, 2, 3}"}"#]),
    },
    assigning_last_false_hides => Case {
        body: r#"VARIABLES x, y
Inv == x < 9
Init == x = 0 /\ y = {1, 2, 3}
Next == x < 3 /\ UNCHANGED y /\ (\A i \in y : (x' = x + 1 \/ x' = x + 2) /\ (i < 3 \/ i < 4) /\ (IF i = 2 THEN <<1>>[i + 5] = 1 ELSE i # 3))"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((1, 1, 1)),
    },
    assigning => Case {
        body: r#"VARIABLES x, y
Inv == x < 9
Init == x = 0 /\ y = {1, 2}
Next == x < 3 /\ UNCHANGED y /\ (\A i \in y : (x' = x + 1 \/ x' = x + 2) /\ (i < 3 \/ i < 2 \/ i = 1) /\ <<1, 2, 3>>[i] = i)"#,
        cfg: "INVARIANT Inv",
        want: Want::Passes((5, 7, 3)),
    },
}

crate::support::case_tests! {
    /// TLC lists the factors of a product, a record set or a function set in turn and stops at an
    /// empty one, so a later one may be no set
    an_empty_factor_ends_the_listing, agrees_or_refuses;
    quantified => Case {
        body: r#"VARIABLES x, y, z
Init == x = 0 /\ ((y = {} /\ z = 5) \/ (y = {1} /\ z = {2}))
Next == x < 2 /\ x' = x + 1 /\ \A a \in (y \X z) : a[1] < 9 /\ UNCHANGED <<y, z>>"#,
        cfg: "",
        want: Want::Stops(75, "incomplete_successor", (2, 3, 1), &[r#"{"x":"0","y":"{}","z":"5"}"#, r#"{"x":"1","y":"null","z":"null"}"#]),
    },
    functions => Case {
        body: r#"VARIABLES x, y, z
Init == x = 0 /\ ((y = {} /\ z = 5) \/ (y = {1} /\ z = {2}))
Next == x < 2 /\ x' = x + 1 /\ \A a \in [y -> z] : a # <<9>> /\ UNCHANGED <<y, z>>"#,
        cfg: "",
        want: Want::Passes((6, 6, 3)),
    },
    records => Case {
        body: r#"VARIABLES x, y, z
Init == x = 0 /\ ((y = {} /\ z = 5) \/ (y = {1} /\ z = {2}))
Next == x < 2 /\ x' = x + 1 /\ \A a \in [a: y, b: z] : a.a < 9 /\ UNCHANGED <<y, z>>"#,
        cfg: "",
        want: Want::Stops(75, "incomplete_successor", (2, 3, 1), &[r#"{"x":"0","y":"{}","z":"5"}"#, r#"{"x":"1","y":"null","z":"null"}"#]),
    },
    chosen => Case {
        body: r#"VARIABLES x, y, z
Init == x = 0 /\ ((y = {} /\ z = 5) \/ (y = {1} /\ z = {2}))
Next == x < 2 /\ x' = x + 1 /\ (CHOOSE a \in [y -> z] : TRUE) # <<7>> /\ UNCHANGED <<y, z>>"#,
        cfg: "",
        want: Want::Passes((6, 6, 3)),
    },
    counted => Case {
        body: r#"VARIABLES x, y, z
Init == x = 0 /\ ((y = {} /\ z = 5) \/ (y = {1} /\ z = {2}))
Next == x < 2 /\ x' = x + 1 /\ Cardinality([y -> z]) < 5 /\ UNCHANGED <<y, z>>"#,
        cfg: "",
        want: Want::Passes((6, 6, 3)),
    },
    record_count => Case {
        body: r#"VARIABLES x, y, z
Init == x = 0 /\ ((y = {} /\ z = 5) \/ (y = {1} /\ z = {2}))
Next == x < 2 /\ x' = x + 1 /\ Cardinality([a: y, b: z]) < 5 /\ UNCHANGED <<y, z>>"#,
        cfg: "",
        want: Want::Passes((6, 6, 3)),
    },
    three => Case {
        body: r#"VARIABLES x, y, z
Init == x = 0 /\ ((y = {} /\ z = 5) \/ (y = {1} /\ z = {2}))
Next == x < 2 /\ x' = x + 1 /\ \A a \in ({1} \X y \X z) : a[1] < 9 /\ UNCHANGED <<y, z>>"#,
        cfg: "",
        want: Want::Stops(75, "incomplete_successor", (2, 3, 1), &[r#"{"x":"0","y":"{}","z":"5"}"#, r#"{"x":"1","y":"null","z":"null"}"#]),
    },
    constructor => Case {
        body: r#"VARIABLES x, y, z
Init == x = 0 /\ ((y = {} /\ z = 5) \/ (y = {1} /\ z = {2}))
Next == x < 2 /\ x' = x + 1 /\ [a \in (y \X z) |-> 1] # <<7>> /\ UNCHANGED <<y, z>>"#,
        cfg: "",
        want: Want::Stops(75, "next_evaluation", (3, 3, 2), &[r#"{"x":"0","y":"{1}","z":"{2}"}"#]),
    },
    model_value_beside => Case {
        body: r#"CONSTANT mv
VARIABLES x, y, z
Init == x = 0 /\ ((y = mv /\ z = 5) \/ (y = <<1>> /\ z = {2}))
Next == x < 2 /\ x' = x + 1 /\ y # [i \in z |-> 1] /\ UNCHANGED <<y, z>>"#,
        cfg: "CONSTANT mv = mv",
        want: Want::Passes((6, 6, 3)),
    },
}

crate::support::case_tests! {
    /// Two sets of functions compare their domains and ranges, and a model value equals no set, without
    /// TLC listing either
    a_side_tlc_never_lists, agrees_or_refuses;
    function_sets => Case {
        body: r#"VARIABLES x, y, z
Init == x = 0 /\ ((y = {} /\ z = 5) \/ (y = {1} /\ z = {2}))
Next == x < 2 /\ x' = x + 1 /\ {<<>>} = [y -> z] /\ UNCHANGED <<y, z>>"#,
        cfg: "",
        want: Want::Passes((4, 4, 3)),
    },
    products => Case {
        body: r#"VARIABLES x, y, z
Init == x = 0 /\ ((y = {} /\ z = 5) \/ (y = {1} /\ z = {2}))
Next == x < 2 /\ x' = x + 1 /\ {} = (y \X z) /\ UNCHANGED <<y, z>>"#,
        cfg: "",
        want: Want::Passes((4, 4, 3)),
    },
    unequal => Case {
        body: r#"VARIABLES x, y, z
Init == x = 0 /\ ((y = {} /\ z = 5) \/ (y = {1} /\ z = {2}))
Next == x < 2 /\ x' = x + 1 /\ (y \X z) # {7} /\ UNCHANGED <<y, z>>"#,
        cfg: "",
        want: Want::Stops(75, "next_evaluation", (3, 3, 2), &[r#"{"x":"0","y":"{1}","z":"{2}"}"#]),
    },
    model_value => Case {
        body: r#"CONSTANT mv
VARIABLES x, y, z
Init == x = 0 /\ ((y = mv /\ z = 5) \/ (y = mv /\ z = {2}))
Next == x < 2 /\ x' = x + 1 /\ mv # [i \in z |-> 1] /\ UNCHANGED <<y, z>>"#,
        cfg: "CONSTANT mv = mv",
        want: Want::Passes((6, 6, 3)),
    },
    model_value_left => Case {
        body: r#"CONSTANT mv
VARIABLES x, y, z
Init == x = 0 /\ ((y = mv /\ z = 5) \/ (y = mv /\ z = {2}))
Next == x < 2 /\ x' = x + 1 /\ y # [z -> {1}] /\ UNCHANGED <<y, z>>"#,
        cfg: "CONSTANT mv = mv",
        want: Want::Passes((6, 6, 3)),
    },
}

crate::support::case_tests! {
    /// TLC keeps these sets as written until it lists them, so an operand that is no set fails only then
    a_lazy_set_of_no_set, agrees_or_refuses;
    cap => Case {
        body: r#"VARIABLES x, y, z
Init == x = 0 /\ ((y = 5 /\ z = {1}) \/ (y = {{3}} /\ z = {{}}))
Next == x < 2 /\ x' = x + 1 /\ Len(<<(SUBSET z) \cap y>>) = 1 /\ UNCHANGED <<y, z>>"#,
        cfg: "",
        want: Want::Stops(75, "next_evaluation", (3, 3, 2), &[r#"{"x":"0","y":"{{3}}","z":"{{}}"}"#]),
    },
    subset => Case {
        body: r#"VARIABLES x, y, z
Init == x = 0 /\ ((y = 5 /\ z = {1}) \/ (y = {{3}} /\ z = {{}}))
Next == x < 2 /\ x' = x + 1 /\ Len(<<SUBSET y>>) = 1 /\ UNCHANGED <<y, z>>"#,
        cfg: "",
        want: Want::Passes((6, 6, 3)),
    },
    union => Case {
        body: r#"VARIABLES x, y, z
Init == x = 0 /\ ((y = 5 /\ z = {1}) \/ (y = {{3}} /\ z = {{}}))
Next == x < 2 /\ x' = x + 1 /\ Len(<<UNION y>>) = 1 /\ UNCHANGED <<y, z>>"#,
        cfg: "",
        want: Want::Passes((6, 6, 3)),
    },
    counted => Case {
        body: r#"VARIABLES x, y, z
Init == x = 0 /\ ((y = 5 /\ z = {1}) \/ (y = {{3}} /\ z = {{}}))
Next == x < 2 /\ x' = x + 1 /\ Cardinality({SUBSET y}) = 1 /\ UNCHANGED <<y, z>>"#,
        cfg: "",
        want: Want::Passes((6, 6, 3)),
    },
    members => Case {
        body: r#"VARIABLES x, y, z
Init == x = 0 /\ ((y = 5 /\ z = {1}) \/ (y = {{3}} /\ z = {{}}))
Next == x < 2 /\ x' = x + 1 /\ Len(<<UNION z>>) = 1 /\ UNCHANGED <<y, z>>"#,
        cfg: "",
        want: Want::Passes((6, 6, 3)),
    },
    in_a_union => Case {
        body: r#"VARIABLES x, y, z
Init == x = 0 /\ ((y = 5 /\ z = {1}) \/ (y = {{3}} /\ z = {{}}))
Next == x < 2 /\ x' = x + 1 /\ {} \in (SUBSET z) \cup y /\ UNCHANGED <<y, z>>"#,
        cfg: "",
        want: Want::Passes((6, 6, 3)),
    },
}

crate::support::case_tests! {
    /// TLC tests that a bound is a set, and that an applied value is a function, before it evaluates
    /// what follows
    what_fails_first, agrees;
    bound => Case {
        body: r#"VARIABLES x, y, z
H == Head(SubSeq(<<1>>, x + 2, 1))
Init == x = 0 /\ ((y = 5 /\ z = 5) \/ (y = 6 /\ z = {1}))
Next == x < 2 /\ x' = x + 1 /\ \A i \in z, j \in H : TRUE /\ UNCHANGED <<y, z>>"#,
        cfg: "",
        want: Want::Stops(75, "next_evaluation", (2, 2, 1), &[r#"{"x":"0","y":"5","z":"5"}"#]),
    },
    images => Case {
        body: r#"VARIABLES x, y, z
H == Head(SubSeq(<<1>>, x + 2, 1))
Init == x = 0 /\ ((y = 5 /\ z = 5) \/ (y = 6 /\ z = {1}))
Next == x < 2 /\ x' = x + 1 /\ {<<i, j>> : i \in y, j \in H} = z /\ UNCHANGED <<y, z>>"#,
        cfg: "",
        want: Want::Stops(75, "next_evaluation", (2, 2, 1), &[r#"{"x":"0","y":"5","z":"5"}"#]),
    },
    applied => Case {
        body: r#"VARIABLES x, y, z
H == Head(SubSeq(<<1>>, x + 2, 1))
Init == x = 0 /\ ((y = 5 /\ z = 5) \/ (y = 6 /\ z = {1}))
Next == x < 2 /\ x' = x + 1 /\ (IF y = 5 THEN 5 ELSE <<1>>)[H] = {} /\ UNCHANGED <<y, z>>"#,
        cfg: "",
        want: Want::Stops(75, "next_evaluation", (2, 2, 1), &[r#"{"x":"0","y":"5","z":"5"}"#]),
    },
    applied_case => Case {
        body: r#"VARIABLES x, y, z
H == Head(SubSeq(<<1>>, x + 2, 1))
Init == x = 0 /\ ((y = 5 /\ z = 5) \/ (y = 6 /\ z = {1}))
Next == x < 2 /\ x' = x + 1 /\ (CASE y = 5 -> 5 [] OTHER -> <<1>>)[H] = {} /\ UNCHANGED <<y, z>>"#,
        cfg: "",
        want: Want::Stops(75, "next_evaluation", (2, 2, 1), &[r#"{"x":"0","y":"5","z":"5"}"#]),
    },
    key => Case {
        body: r#"VARIABLES x, y, z
H == Head(SubSeq(<<1>>, x + 2, 1))
Init == x = 0 /\ ((y = 5 /\ z = 5) \/ (y = 6 /\ z = {1}))
Next == x < 2 /\ x' = x + 1 /\ [i \in z, j \in H |-> 1] = 1 /\ UNCHANGED <<y, z>>"#,
        cfg: "",
        want: Want::Stops(255, "next_evaluation", (2, 2, 1), &[r#"{"x":"0","y":"5","z":"5"}"#]),
    },
}

crate::support::case_tests! {
    /// A bound TLC cannot list fails before it evaluates the next bound
    a_bound_is_opened_before_the_next, agrees;
    subset => Case {
        body: r#"VARIABLES x, y, z
H == Head(SubSeq(<<1>>, x + 2, 1))
Init == x = 0 /\ ((y = 5 /\ z = 5) \/ (y = 6 /\ z = {1}))
Next == x < 2 /\ x' = x + 1 /\ (\A i \in SUBSET z, j \in H : TRUE) /\ UNCHANGED <<y, z>>"#,
        cfg: "",
        want: Want::Stops(75, "next_evaluation", (2, 2, 1), &[r#"{"x":"0","y":"5","z":"5"}"#]),
    },
    union => Case {
        body: r#"VARIABLES x, y, z
H == Head(SubSeq(<<1>>, x + 2, 1))
Init == x = 0 /\ ((y = 5 /\ z = 5) \/ (y = 6 /\ z = {1}))
Next == x < 2 /\ x' = x + 1 /\ {<<i, j>> : i \in UNION z, j \in H} = {} /\ UNCHANGED <<y, z>>"#,
        cfg: "",
        want: Want::Stops(75, "next_evaluation", (2, 2, 1), &[r#"{"x":"0","y":"5","z":"5"}"#]),
    },
    product => Case {
        body: r#"VARIABLES x, y, z
H == Head(SubSeq(<<1>>, x + 2, 1))
Init == x = 0 /\ ((y = 5 /\ z = 5) \/ (y = 6 /\ z = {1}))
Next == x < 2 /\ x' = x + 1 /\ (\A i \in (z \X {1}), j \in H : TRUE) /\ UNCHANGED <<y, z>>"#,
        cfg: "",
        want: Want::Stops(75, "next_evaluation", (2, 2, 1), &[r#"{"x":"0","y":"5","z":"5"}"#]),
    },
    functions => Case {
        body: r#"VARIABLES x, y, z
H == Head(SubSeq(<<1>>, x + 2, 1))
Init == x = 0 /\ ((y = 5 /\ z = 5) \/ (y = 6 /\ z = {1}))
Next == x < 2 /\ x' = x + 1 /\ {<<i, j>> : i \in [z -> {1}], j \in H} = {} /\ UNCHANGED <<y, z>>"#,
        cfg: "",
        want: Want::Stops(75, "next_evaluation", (2, 2, 1), &[r#"{"x":"0","y":"5","z":"5"}"#]),
    },
    witness => Case {
        body: r#"VARIABLES x, y, z
H == Head(SubSeq(<<1>>, x + 2, 1))
Init == x = 0 /\ ((y = 5 /\ z = 5) \/ (y = 6 /\ z = {1}))
Next == x < 2 /\ (\E i \in z, j \in H : x' = x) /\ UNCHANGED <<y, z>>"#,
        cfg: "",
        want: Want::Stops(75, "next_evaluation", (2, 2, 1), &[r#"{"x":"0","y":"5","z":"5"}"#]),
    },
}

crate::support::case_tests! {
    /// An operator that lists or tests a set TLC keeps over what is no set raises the error
    listing_a_set_of_no_set, agrees;
    power_bound => Case {
        body: r#"VARIABLES x, y
Init == x = 0 /\ y = {1}
Next == x = 0 /\ x' = 1 /\ (\A b \in SUBSET x : TRUE) /\ y' = y"#,
        cfg: "",
        want: Want::Stops(75, "next_evaluation", (1, 1, 1), &[r#"{"x":"0","y":"{1}"}"#]),
    },
    power_counted => Case {
        body: r#"VARIABLES x, y
Init == x = 0 /\ y = {1}
Next == x = 0 /\ x' = 1 /\ Cardinality(SUBSET x) = 0 /\ y' = y"#,
        cfg: "",
        want: Want::Stops(75, "next_evaluation", (1, 1, 1), &[r#"{"x":"0","y":"{1}"}"#]),
    },
    power_subset => Case {
        body: r#"VARIABLES x, y
Init == x = 0 /\ y = {1}
Next == x = 0 /\ x' = 1 /\ SUBSET x \subseteq {2} /\ y' = y"#,
        cfg: "",
        want: Want::Stops(75, "next_evaluation", (1, 1, 1), &[r#"{"x":"0","y":"{1}"}"#]),
    },
    union_member => Case {
        body: r#"VARIABLES x, y
Init == x = 0 /\ y = {1}
Next == x = 0 /\ x' = 1 /\ 1 \in UNION x /\ y' = y"#,
        cfg: "",
        want: Want::Stops(75, "next_evaluation", (1, 1, 1), &[r#"{"x":"0","y":"{1}"}"#]),
    },
    union_finite => Case {
        body: r#"VARIABLES x, y
Init == x = 0 /\ y = {1}
Next == x = 0 /\ x' = 1 /\ IsFiniteSet(UNION x) /\ y' = y"#,
        cfg: "",
        want: Want::Stops(75, "next_evaluation", (1, 1, 1), &[r#"{"x":"0","y":"{1}"}"#]),
    },
    union_product => Case {
        body: r#"VARIABLES x, y
Init == x = 0 /\ y = {1}
Next == x = 0 /\ x' = 1 /\ <<1,1>> \in (UNION x \X {1}) /\ y' = y"#,
        cfg: "",
        want: Want::Stops(75, "next_evaluation", (1, 1, 1), &[r#"{"x":"0","y":"{1}"}"#]),
    },
    filter_subset => Case {
        body: r#"VARIABLES x, y
Init == x = 0 /\ y = {1}
Next == x = 0 /\ x' = 1 /\ y \subseteq {a \in x : TRUE} /\ y' = y"#,
        cfg: "",
        want: Want::Stops(75, "next_evaluation", (1, 1, 1), &[r#"{"x":"0","y":"{1}"}"#]),
    },
    filter_met => Case {
        body: r#"VARIABLES x, y
Init == x = 0 /\ y = {1}
Next == x = 0 /\ x' = 1 /\ y' = {a \in x : TRUE} \cap {1}"#,
        cfg: "",
        want: Want::Stops(75, "next_evaluation", (1, 1, 1), &[r#"{"x":"0","y":"{1}"}"#]),
    },
    filter_within => Case {
        body: r#"VARIABLES x, y
Init == x = 0 /\ y = {1}
Next == x = 0 /\ x' = 1 /\ {1} \in SUBSET {a \in x : TRUE} /\ y' = y"#,
        cfg: "",
        want: Want::Stops(75, "next_evaluation", (1, 1, 1), &[r#"{"x":"0","y":"{1}"}"#]),
    },
}

crate::support::case_tests! {
    /// So does one that lists a union or a difference TLC keeps over such an operand
    listing_a_kept_operand, agrees;
    union => Case {
        body: r#"VARIABLES x, y
Init == x = 0 /\ y = {1}
Next == x = 0 /\ x' = 1 /\ Cardinality(({a \in x : TRUE} \cup {1})) = 0 /\ y' = y"#,
        cfg: "",
        want: Want::Stops(75, "next_evaluation", (1, 1, 1), &[r#"{"x":"0","y":"{1}"}"#]),
    },
    swapped => Case {
        body: r#"VARIABLES x, y
Init == x = 0 /\ y = {1}
Next == x = 0 /\ x' = 1 /\ y = ({1} \cup {a \in x : TRUE}) /\ y' = y"#,
        cfg: "",
        want: Want::Stops(75, "next_evaluation", (1, 1, 1), &[r#"{"x":"0","y":"{1}"}"#]),
    },
    tested => Case {
        body: r#"VARIABLES x, y
Init == x = 0 /\ y = {1}
Next == x = 0 /\ x' = 1 /\ 3 \in ({a \in x : TRUE} \cup {1}) /\ y' = y"#,
        cfg: "",
        want: Want::Stops(75, "next_evaluation", (1, 1, 1), &[r#"{"x":"0","y":"{1}"}"#]),
    },
    difference => Case {
        body: r#"VARIABLES x, y
Init == x = 0 /\ y = {1}
Next == x = 0 /\ x' = 1 /\ (\A b \in ({a \in x : TRUE} \ {1}) : TRUE) /\ y' = y"#,
        cfg: "",
        want: Want::Stops(75, "next_evaluation", (1, 1, 1), &[r#"{"x":"0","y":"{1}"}"#]),
    },
}

crate::support::case_tests! {
    /// A value of any kind is asked whether it is a sequence of a set. TLC reports one that is
    /// no sequence, and answers for a model value
    a_member_of_seq_of_any_kind, agrees;
    string => Case {
        body: r#"VARIABLES x, y
Init == x = 0 /\ (y = <<1, 2>> \/ y = "ab")
Next == x < 2 /\ x' = x + 1 /\ y' = y /\ y \in Seq({1, 2, 5})"#,
        cfg: "",
        want: Want::Stops(255, "next_evaluation", (3, 3, 2), &[r#"{"x":"0","y":"\"ab\""}"#]),
    },
    integer => Case {
        body: r#"VARIABLES x, y
Init == x = 0 /\ (y = <<1, 2>> \/ y = 4)
Next == x < 2 /\ x' = x + 1 /\ y' = y /\ y \in Seq({1, 2, 5})"#,
        cfg: "",
        want: Want::Stops(255, "next_evaluation", (3, 3, 2), &[r#"{"x":"0","y":"4"}"#]),
    },
    set => Case {
        body: r#"VARIABLES x, y
Init == x = 0 /\ (y = <<1, 2>> \/ y = {1})
Next == x < 2 /\ x' = x + 1 /\ y' = y /\ y \in Seq({1, 2, 5})"#,
        cfg: "",
        want: Want::Stops(255, "next_evaluation", (3, 3, 2), &[r#"{"x":"0","y":"{1}"}"#]),
    },
    model_value => Case {
        body: r#"CONSTANT mv
VARIABLES x, y
Init == x = 0 /\ (y = <<1, 2>> \/ y = mv)
Next == x < 2 /\ x' = x + 1 /\ y' = y /\ (y \in Seq({1, 2, 5}) \/ x = 1)"#,
        cfg: "CONSTANT mv = mv",
        want: Want::Passes((4, 4, 3)),
    },
    function => Case {
        body: r#"VARIABLES x, y
Init == x = 0 /\ (y = <<1, 2>> \/ y = [i \in {2} |-> 1])
Next == x < 2 /\ x' = x + 1 /\ y' = y /\ y \in Seq({1, 2, 5})"#,
        cfg: "",
        want: Want::Stops(255, "next_evaluation", (3, 3, 2), &[r#"{"x":"0","y":"(2 :> 1)"}"#]),
    },
    run => Case {
        body: r#"VARIABLES x, y
Init == x = 0 /\ (y = <<1, 2>> \/ y = [i \in 1..3 |-> i] \/ y = [a |-> 1])
Next == x < 2 /\ x' = x + 1 /\ y' = y /\ (y \in Seq({1, 2, 5}) \/ x > 0 \/ y = y)"#,
        cfg: "",
        want: Want::Stops(255, "next_evaluation", (5, 5, 2), &[r#"{"x":"0","y":"[a |-> 1]"}"#]),
    },
    record => Case {
        body: r#"VARIABLES x, y
Init == x = 0 /\ (y = <<1, 2>> \/ y = <<>> \/ y = [a |-> 1])
Next == x < 2 /\ x' = x + 1 /\ y' = y /\ y \notin Seq({1, 5})"#,
        cfg: "",
        want: Want::Stops(255, "next_evaluation", (4, 4, 2), &[r#"{"x":"0","y":"[a |-> 1]"}"#]),
    },
    naturals => Case {
        body: r#"VARIABLES x, y
Init == x = 0 /\ (y = <<1, 2>> \/ y = TRUE)
Next == x < 2 /\ x' = x + 1 /\ y' = y /\ (y \in Seq(Nat) /\ x < 5)"#,
        cfg: "",
        want: Want::Stops(255, "next_evaluation", (3, 3, 2), &[r#"{"x":"0","y":"TRUE"}"#]),
    },
    nested => Case {
        body: r#"VARIABLES x, y
Init == x = 0 /\ (y = <<1, 2>> \/ y = [a |-> 1])
Next == x < 2 /\ x' = x + 1 /\ y' = y /\ y \in Seq(Seq(Nat))"#,
        cfg: "",
        want: Want::Stops(255, "next_evaluation", (2, 2, 1), &[r#"{"x":"0","y":"<<1, 2>>"}"#]),
    },
}

crate::support::case_tests! {
    /// The member of a tuple bound is taken apart only in a context that TLC reaches
    a_tuple_bound_no_context_reaches, agrees;
    first => Case {
        body: r#"VARIABLES x, y
Init == x = 0 /\ (y = {<<1, 2>>} \/ y = {<<1, 2, 3>>})
Next == x < 2 /\ x' = x + 1 /\ y' = y /\ \A c \in {}, <<a, b>> \in y : a = 7"#,
        cfg: "",
        want: Want::Passes((6, 6, 3)),
    },
    last => Case {
        body: r#"VARIABLES x, y
Init == x = 0 /\ (y = {<<1, 2>>} \/ y = {<<1, 2, 3>>})
Next == x < 2 /\ x' = x + 1 /\ y' = y /\ \A <<a, b>> \in y, c \in {} : a = 7"#,
        cfg: "",
        want: Want::Passes((6, 6, 3)),
    },
    runtime => Case {
        body: r#"VARIABLES x, y
Init == x = 0 /\ (y = {<<1, 2>>} \/ y = {<<1, 2, 3>>})
Next == x < 2 /\ x' = x + 1 /\ y' = y /\ \A c \in {z \in {x} : z > 5}, <<a, b>> \in y : a = 7"#,
        cfg: "",
        want: Want::Passes((6, 6, 3)),
    },
    reached => Case {
        body: r#"VARIABLES x, y
Init == x = 0 /\ (y = {<<1, 2>>} \/ y = {<<1, 2, 3>>})
Next == x < 2 /\ x' = x + 1 /\ y' = y /\ \A <<a, b>> \in y : a = 7 \/ TRUE"#,
        cfg: "",
        want: Want::Stops(75, "next_evaluation", (3, 3, 2), &[r#"{"x":"0","y":"{<<1, 2, 3>>}"}"#]),
    },
}

crate::support::case_tests! {
    /// `\A x \in S : P` holds of an empty `S`, whatever `P` says of the variables
    an_empty_set_asks_nothing_of_the_body, agrees;
    initial => Case {
        body: r#"VARIABLES x, y
Init == x = 0 /\ y = 3 /\ \A c \in {z \in {x} : z > 5} : y = 2
Next == x < 2 /\ x' = x + 1 /\ y' = y"#,
        cfg: "",
        want: Want::Passes((3, 3, 3)),
    },
    initial_member => Case {
        body: r#"VARIABLES x, y
Init == x = 0 /\ y \in {2, 3} /\ \A c \in {z \in {y} : z > 2} : x = 2
Next == x < 2 /\ x' = x + 1 /\ y' = y"#,
        cfg: "",
        want: Want::Passes((3, 3, 3)),
    },
    sometimes => Case {
        body: r#"VARIABLES x, y
Init == x = 0 /\ y = 3
Next == x < 6 /\ x' = x + 1 /\ y' = y /\ \A c \in {z \in {x} : z > 3} : y = 2"#,
        cfg: "",
        want: Want::Passes((5, 5, 5)),
    },
    nested => Case {
        body: r#"VARIABLES x, y
Init == x = 0 /\ y = 3
Next == x < 2 /\ x' = x + 1 /\ y' = y /\ (\A c \in {z \in {x} : z > 5} : \E d \in {1} : y = 2)"#,
        cfg: "",
        want: Want::Passes((3, 3, 3)),
    },
    applied => Case {
        body: r#"VARIABLES x, y
Init == x = 0 /\ y = 3
All(S, P(_)) == \A c \in S : P(c)
Next == x < 2 /\ x' = x + 1 /\ y' = y /\ All({z \in {x} : z > 5}, LAMBDA c : y = 2)"#,
        cfg: "",
        want: Want::Passes((3, 3, 3)),
    },
    branch => Case {
        body: r#"VARIABLES x, y
Init == x = 0 /\ y = 3
Next == x < 2 /\ x' = x + 1 /\ (IF \A c \in {z \in {x} : z > 5} : y = 2 THEN y' = 4 ELSE y' = 5)"#,
        cfg: "",
        want: Want::Passes((3, 3, 3)),
    },
    assigns => Case {
        body: r#"VARIABLES x, y
Init == x = 0 /\ y = 3
Next == x < 2 /\ x' = x + 1 /\ (\A c \in {z \in {x, 7} : z > 5} : y' = 2)"#,
        cfg: "",
        want: Want::Passes((3, 3, 3)),
    },
    symmetry => Case {
        body: r#"CONSTANT S
VARIABLES x, y
Init == x = 0 /\ y = S
Next == x < 2 /\ x' = x + 1 /\ y' = y /\ \A c \in {z \in y : x > 5} : y = {}
Sym == Permutations(S)"#,
        cfg: "CONSTANT S = {a, b}\nSYMMETRY Sym",
        want: Want::Passes((3, 3, 3)),
    },
}

crate::support::case_tests! {
    /// The variables keep what the conjuncts beside such a `\A` give them
    an_empty_set_leaves_the_state, agrees;
    after => Case {
        body: r#"VARIABLES x, y
Init == x = 0 /\ y = 3
Next == x < 2 /\ x' = x + 1 /\ y' = y /\ (\A c \in {z \in {x} : z > 5} : y = 2)"#,
        cfg: "",
        want: Want::Passes((3, 3, 3)),
    },
    before => Case {
        body: r#"VARIABLES x, y
Init == x = 0 /\ y = 3
Next == x < 2 /\ x' = x + 1 /\ (\A c \in {z \in {x} : z > 5} : y = 2) /\ y' = y"#,
        cfg: "",
        want: Want::Passes((3, 3, 3)),
    },
    constant => Case {
        body: r#"VARIABLES x, y
Init == x = 0 /\ y = 3
Next == x < 2 /\ x' = x + 1 /\ (\A c \in {z \in {x} : z > 5} : y = 2) /\ y' = 3"#,
        cfg: "",
        want: Want::Passes((3, 3, 3)),
    },
    primed => Case {
        body: r#"VARIABLES x, y
Init == x = 0 /\ y = 3
Next == x < 2 /\ x' = x + 1 /\ y' = 3 /\ (\A c \in {z \in {x} : z > 5} : y' = 2)"#,
        cfg: "",
        want: Want::Passes((3, 3, 3)),
    },
    order => Case {
        body: r#"VARIABLES x, y
Init == x = 0 /\ y = 3
Next == x < 2 /\ x' = x + 1 /\ y' = y /\ (\A c \in {z \in {x} : z > 5} : y < 2)"#,
        cfg: "",
        want: Want::Passes((3, 3, 3)),
    },
    set => Case {
        body: r#"VARIABLES x, y
Init == x = 0 /\ y = {3}
Next == x < 2 /\ x' = x + 1 /\ y' = y /\ (\A c \in {z \in {x} : z > 5} : y = {2})"#,
        cfg: "",
        want: Want::Passes((3, 3, 3)),
    },
}
