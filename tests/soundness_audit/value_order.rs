//! TLC orders sets by size and members, and functions by their current domain order

use crate::evaluation_order::{
    Answer, Decline, assert_answer, assert_declined_from, assert_verdict_declined,
    initial_failure_answered,
};
use crate::harness::{AUTO_COLD, counts};
use crate::support::{
    BACKENDS, Expect, Run, Tlc, Verdict, assert_report, assert_verdict, assert_verdict_past, check,
    check_every_run, check_modes_with_args, stopped_counts, write_spec,
};
use serde_json::{Value, json};

fn verify(body: &str, config: &str, want: Tlc<'_>, compiled: Tlc<'_>) {
    let tla = format!("---- MODULE M ----\nEXTENDS Naturals, TLC, {body}\n====\n");
    let cfg = format!("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n{config}\n");
    for (run, code, report) in check_every_run(&tla, &cfg, &[], &[]) {
        let expected = Expect {
            tier0: want,
            compiled,
            compact: compiled,
        }
        .of(run);
        let at = format!("{run:?} {body}");
        let report = assert_report(&at, code, report, &expected);
        if matches!(expected, Tlc::Refused) {
            assert_eq!(report["result"], "stopped", "{at}");
            assert!(
                report["trace"].is_null() && report["stats"].is_null(),
                "{at}"
            );
        }
    }
}

/// Asserts `run` gives `want` on the interpreter and the default backend, while a forced
/// compiled backend declines for `why`, as [`assert_declined_from`] says
fn answer_or_declined(
    at: &str,
    run: Run,
    code: Option<i32>,
    v: &Value,
    why: Decline,
    want: &Answer,
) {
    match run {
        Run::Interp | Run::AutoCold | Run::AutoWarm => assert_answer(at, code, v, want),
        Run::Jit | Run::JitCompact | Run::JitSpill | Run::Rustc => {
            assert_declined_from(at, code, v, why, want);
        }
    }
}

/// Asserts as [`verify`] does, where the forced compiled backends decline for `why`
fn verify_declined(body: &str, config: &str, want: Answer, why: Decline) {
    let tla = format!("---- MODULE M ----\nEXTENDS Naturals, TLC, {body}\n====\n");
    let cfg = format!("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n{config}\n");
    for (run, code, report) in check_every_run(&tla, &cfg, &[], &[]) {
        let at = format!("{run:?} {body}");
        answer_or_declined(&at, run, code, &report, why, &want);
    }
}

/// Where a forced compiler must stop. It stops without an answer, unless an initial state fails
#[derive(Clone, Copy)]
enum DeclinedAt {
    Generation,
    Runner,
}

fn fallback(tla: &str, cfg: &str, want: Answer, stage: DeclinedAt) {
    for (run, code, v) in check_every_run(tla, cfg, &[], &[]) {
        let at = format!("{run:?} {tla}");
        match run {
            Run::Interp | Run::AutoCold | Run::AutoWarm => assert_answer(&at, code, &v, &want),
            Run::Jit | Run::JitCompact | Run::JitSpill | Run::Rustc => {
                let by_runner = matches!(stage, DeclinedAt::Runner);
                if initial_failure_answered(&at, code, &v, by_runner, &want) {
                    continue;
                }
                let (kind, reason) = match stage {
                    DeclinedAt::Generation => ("generation", "unsupported"),
                    DeclinedAt::Runner => ("runner", "unsettled"),
                };
                assert_eq!(code, Some(1), "{at}: {v}");
                assert_eq!(v["result"], "stopped", "{at}: {v}");
                assert_eq!(v["error"]["kind"], kind, "{at}: {v}");
                assert_eq!(v["error"]["reason"], reason, "{at}: {v}");
                for field in ["stats", "trace", "violation", "compiled_bfs", "stopped_bfs"] {
                    assert!(v[field].is_null(), "{field}: {at}: {v}");
                }
            }
        }
    }
}

#[test]
fn initial_function_graphs_replay_on_a_compiled_violation() {
    for (domain, graph) in [
        (
            r"S \X S",
            json!([[[0, 0], 0], [[0, 1], 0], [[1, 0], 0], [[1, 1], 0]]),
        ),
        (
            "SUBSET S",
            json!([[[], 0], [[0], 0], [[1], 0], [[0, 1], 0]]),
        ),
    ] {
        let dir = tempfile::tempdir().unwrap();
        let (spec, cfg) = write_spec(
            dir.path(),
            "M",
            &format!(
                r"---- MODULE M ----
VARIABLES x, f
S == {{0,1}}
Init == x = 0 /\ f = [s \in {domain} |-> 0]
Next == x' = 1 /\ UNCHANGED f
Inv == x = 0
===="
            ),
            "INIT Init NEXT Next INVARIANT Inv",
        );
        let trace = [0, 1].map(|x| json!({"x":x,"f":graph}));
        for backend in ["interp", AUTO_COLD, "jit"] {
            let (code, v) = check(&spec, &cfg, backend, &[]);
            let v = assert_report(backend, code, v, &Tlc::Violated("Inv", &trace));
            assert_eq!(counts(&v), (2, 2, 2));
            if backend == "jit" {
                assert_eq!(v["cpu_backend"], "jit");
            }
        }
    }
}

#[test]
fn an_alias_can_show_a_function_on_a_product() {
    let dir = tempfile::tempdir().unwrap();
    let (spec, cfg) = write_spec(
        dir.path(),
        "M",
        r"---- MODULE M ----
VARIABLE x
S == {0,1}
Init == x = 0
Next == x' = 1
Inv == x = 0
A == [edges |-> [s \in S \X S |-> x]]
====",
        "INIT Init NEXT Next INVARIANT Inv ALIAS A",
    );
    let trace = [0, 1].map(|x| json!({"edges":[[[0,0],x],[[0,1],x],[[1,0],x],[[1,1],x]]}));
    for backend in ["interp", AUTO_COLD] {
        let (code, v) = check(&spec, &cfg, backend, &[]);
        let v = assert_report(backend, code, v, &Tlc::Violated("Inv", &trace));
        assert_eq!(counts(&v), (2, 2, 2));
        for x in 0..=1 {
            assert_eq!(v["trace"][x]["unaliased"]["vars"], json!({"x":x}));
        }
    }
}

/// TLC writes a function it cannot list as its bounds and the place of its body. The messages
/// are those of TLC 2026.11.28
#[test]
fn a_domain_miss_does_not_require_a_printable_function() {
    let source = [json!({"x":0})];
    let successor = [json!({"x":0}), json!({"x":1})];
    let next_error = Tlc::Successor(75, "next_evaluation", &source);
    for (body, extra, expected, message, totals) in [
        (
            r"F == [n \in Nat |-> n + 1]
Next == x' = F[x - 1]",
            "",
            next_error,
            r"[n \in Nat |-> <expression line 5, col 21 to line 5, col 25 of module M>],
the first argument is:
-1
which is not in its domain.
",
            (1, 1, 1),
        ),
        (
            r"Next == [i, j \in {1,2} |-> x' = i + j][1,3]",
            "",
            next_error,
            r"[i \in {1, 2} |-> <expression line 5, col 29 to line 5, col 38 of module M>],
the argument number 2 is:
3which is not in its domain.
line 5, col 9 to line 5, col 39 of module M",
            (1, 1, 1),
        ),
        (
            r"f[n \in Nat] == IF n = 0 THEN 1 ELSE n * f[n-1]
Next == x' = 1
Inv == f[-x] = 1",
            "INVARIANT Inv",
            Tlc::InvEvaluation(&successor),
            r"[n \in Nat |-> <expression line 5, col 17 to line 5, col 47 of module M>],
the first argument is:
-1
which is not in its domain.
",
            (2, 2, 2),
        ),
        (
            r"Next == x' = x
Inv == [i \in 0..2 |-> 10 \div (i - 1)][x+3] = 0",
            "INVARIANT Inv",
            Tlc::Evaluation,
            r"[i \in 0..2 |-> <expression line 6, col 24 to line 6, col 38 of module M>],
the first argument is:
3
which is not in its domain.
",
            (1, 1, 1),
        ),
        (
            r"F(k) == [n \in Nat, <<a, b>> \in Nat \X {k} |-> n + a]
Next == x' = F(3)[x - 1, <<1, 2>>]",
            "",
            next_error,
            r"[n \in Nat, <<a, b>> \in (Nat \X {3}) |-> <expression line 5, col 49 to line 5, col 53 of module M>],
the argument number 1 is:
-1
which is not in the function's domain (Nat \X (Nat \X {3})).
",
            (1, 1, 1),
        ),
        (
            r#"Next == x' = [n \in {i \in Nat : i > 2}, m, o \in STRING |-> n + 1][x, "a", "b"]"#,
            "",
            next_error,
            r"[n \in {i \in Nat : <expression line 5, col 34 to line 5, col 38 of module M> }, m \in STRING |-> <expression line 5, col 62 to line 5, col 66 of module M>],
the argument number 1 is:
0
which is not in the function's domain ({i \in Nat : <expression line 5, col 34 to line 5, col 38 of module M> } \X STRING \X STRING).
",
            (1, 1, 1),
        ),
    ] {
        let dir = tempfile::tempdir().unwrap();
        let (spec, cfg) = write_spec(
            dir.path(),
            "M",
            &format!(
                "---- MODULE M ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\n{body}\n===="
            ),
            &format!("INIT Init NEXT Next {extra}"),
        );
        for backend in ["interp", AUTO_COLD] {
            let (code, v) = check(&spec, &cfg, backend, &[]);
            let v = assert_report(backend, code, v, &expected);
            assert_eq!(counts(&v), totals);
            assert_eq!(
                v["error"]["message"],
                format!("In applying the function\n{message}")
            );
        }
    }
}

/// `tla` checked with `CONSTANT value` and `--max-set-size 10` on every backend and storage
fn with_cfg_value(module: &str, value: &str) -> Vec<(&'static str, String, Option<i32>, Value)> {
    let tla = format!("---- MODULE M ----\nEXTENDS Naturals\n{module}\n====\n");
    let cfg = format!("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nCONSTANT {value}\n");
    BACKENDS
        .into_iter()
        .chain(["interp"])
        .flat_map(|backend| {
            check_modes_with_args(&tla, &cfg, &[], backend, &["--max-set-size", "10"])
                .into_iter()
                .map(move |(mode, (code, v))| (backend, mode, code, v))
        })
        .collect()
}

fn assert_no_answer(at: &str, code: Option<i32>, v: &Value) {
    assert_eq!(code, Some(1), "{at}");
    assert_eq!(v["result"], "stopped", "{at}");
    assert!(v["stats"].is_null() && v["trace"].is_null(), "{at}");
}

/// TLC reads each cfg set into a vector that cannot grow past `-maxSetSize`, or ten where that
/// is smaller. It counts every written entry, before it asks what the value is for, and exits
/// 255. It sorts a declared constant's value as startup reaches the declaration, and exits 255
/// where two members cannot be compared. It never sorts one a definition is given. The answers
/// are those of TLC 2026.11.28 with `-maxSetSize 10`
#[test]
fn a_cfg_set_tlc_cannot_build_ends_the_run_before_the_search() {
    const ELEVEN: &str = "{1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11}";
    const REPEATS: &str = "{1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1}";
    const TEN: &str = "{1, 2, 3, 4, 5, 6, 7, 8, 9, 10}";
    let oversized = Some("Attempted to construct a set with too many elements (>10).");
    let mixed = Some("Attempted to compare string \"a\" with non-string:\n1");
    for (declared, value, error) in [
        ("D == {5}", format!("D = {ELEVEN}"), oversized),
        ("CONSTANT D", format!("D = {ELEVEN}"), oversized),
        ("CONSTANT D", format!("D = {REPEATS}"), oversized),
        ("CONSTANT D", format!("D = {{{ELEVEN}}}"), oversized),
        ("CONSTANT D(_)", format!("D(1) = {ELEVEN}"), oversized),
        ("CONSTANT D(_)", format!("D({ELEVEN}) = 1"), oversized),
        ("D == {5}", format!("D = {TEN}"), None),
        ("CONSTANT D", format!("D = {TEN}"), None),
        ("CONSTANT D", r#"D = {1, "a"}"#.to_owned(), mixed),
        ("CONSTANT D", r#"D = {{1, "a"}}"#.to_owned(), mixed),
        ("CONSTANT D(_)", r#"D(1) = {1, "a"}"#.to_owned(), mixed),
        ("D == {5}", r#"D = {1, "a"}"#.to_owned(), None),
        ("CONSTANT D", "D = {1, a}".to_owned(), None),
    ] {
        let module = format!("{declared}\nVARIABLE t\nInit == t = 0\nNext == t = 0 /\\ t' = 1");
        for (backend, mode, code, v) in with_cfg_value(&module, &value) {
            let at = format!("{declared} {value} on {mode}: {v}");
            match error {
                Some(message) => {
                    assert_eq!(code, Some(255), "{at}");
                    assert_eq!(v["result"], "error", "{at}");
                    assert_eq!(v["error"]["message"], message, "{at}");
                    assert!(v["stats"].is_null() && v["trace"].is_null(), "{at}");
                }
                None if matches!(backend, "jit" | "rustc") && code == Some(1) => {
                    assert_no_answer(&at, code, &v);
                }
                None => {
                    assert_eq!(code, Some(0), "{at}");
                    assert_eq!(counts(&v), (2, 2, 2), "{at}");
                }
            }
        }
    }
}

/// TLC passes each use of an instantiated definition the substituted expression anew, so the
/// repeats a set was written with count against `-maxSetSize` until that use sorts it. A
/// definition that reads the substitution twice sorts it for its own later read, which no
/// answer here claims to follow. Exits are those of TLC 2026.11.28 with `-maxSetSize 10`
#[test]
fn a_with_substitution_keeps_the_repeats_a_set_was_written_with() {
    const TEN: &str = "{1, 1, 1, 1, 1, 1, 1, 1, 1, 1}";
    const NINE: &str = "{1, 1, 1, 1, 1, 1, 1, 1, 1}";
    const CUP: &str = r"Cup(x) == S \cup {2, 3}";
    const ALL: &str = r"All(x) == \A y \in S : y = 1";
    const BOTH: &str = r"Cup(x) == S \cup {2, 3} = {} /\ (\A y \in S : y = 1)";
    enum Want {
        Pass,
        Oversized,
        Refused,
    }
    use Want::{Oversized, Pass, Refused};
    for (inner, with, value, used, want) in [
        (CUP, "D", TEN, "I!Cup(1) = {}", Oversized),
        (r"Cup == S \cup {2, 3}", "D", TEN, "I!Cup = {}", Oversized),
        (CUP, TEN, TEN, "I!Cup(1) = {}", Oversized),
        (CUP, r"(D \cup {1})", NINE, "I!Cup(1) = {}", Oversized),
        (CUP, "<<D>>[1]", TEN, "I!Cup(1) = {}", Oversized),
        (
            "Cup(x) == S",
            "D",
            TEN,
            r"I!Cup(1) \cup {2, 3} = {}",
            Oversized,
        ),
        (CUP, "D", "{1, 1}", "I!Cup(1) = {}", Pass),
        (ALL, "D", TEN, "I!All(1)", Pass),
        (BOTH, "D", TEN, "I!Cup(1)", Refused),
    ] {
        let module = format!(
            "---- MODULE Inner ----\nCONSTANT S\n{inner}\n====\nD == {{5}}\n\
             I == INSTANCE Inner WITH S <- {with}\nVARIABLE t\nInit == t = 0\n\
             Next == t = 0 /\\ t' = IF {used} THEN 1 ELSE 2"
        );
        for (backend, mode, code, v) in with_cfg_value(&module, &format!("D = {value}")) {
            let at = format!("{inner} WITH {with} on {mode}: {v}");
            if matches!(backend, "jit" | "rustc") && code == Some(1) {
                assert_no_answer(&at, code, &v);
                continue;
            }
            match want {
                Pass => {
                    assert_eq!(code, Some(0), "{at}");
                    assert_eq!(counts(&v), (2, 2, 2), "{at}");
                }
                Oversized => {
                    assert_eq!(code, Some(75), "{at}");
                    assert_eq!(stopped_counts(&v), (1, 1, 1), "{at}");
                }
                Refused => assert_no_answer(&at, code, &v),
            }
        }
    }
}

#[test]
fn one_set_in_two_forms_cannot_get_two_slots() {
    for inv in ["", "INVARIANT Inv"] {
        verify(
            r"FiniteSets
VARIABLE s
S1 == [a : {1}, b : {2}]
S2 == {[a |-> 1, b |-> 2]}
Init == s = {S1}
Next == s' = s \cup {S2}
Inv == Cardinality(s) = 1",
            inv,
            Tlc::Passed((1, 2, 1)),
            Tlc::Passed((1, 2, 1)),
        );
    }
}

#[test]
fn a_smaller_described_set_precedes_a_larger_interval() {
    let trace = [
        json!({"s": "{{[a |-> 1, b |-> 1], [a |-> 1, b |-> 2]}}"}),
        json!({"s": "{{[a |-> 1, b |-> 1], [a |-> 1, b |-> 2]}, 1..3}"}),
    ];
    let want = Answer::violated("Inv", (2, 2, 2), &trace);
    fallback(
        r"---- MODULE M ----
EXTENDS Naturals, TLC, FiniteSets
VARIABLE s
S1 == [a : {1}, b : {1, 2}]
S2 == 1..3
Init == s = {S1}
Next == s' = s \cup {S2}
Inv == Cardinality(s) = 1
====",
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANT Inv\n",
        want,
        DeclinedAt::Runner,
    );
}

#[test]
fn comparison_of_computed_names_depends_on_intern_order() {
    let pass = Tlc::Passed((2, 3, 2));
    verify(
        r"Sequences, SequencesExt
VARIABLE x
Init == x = Len(ToString(10 + 10)) - 2
Next == x' = Len(SetToSeq([a : {ToString(50 + 50), ToString(10 + 10)}])[1].a)
Inv == x \in {0, 2}",
        "INVARIANT Inv",
        pass,
        Tlc::Refused,
    );
    verify(
        r"Sequences
VARIABLE x
Init == x = Len(ToString(10 + 10)) - 2
Next == LET S1 == [a : {ToString(50 + 50)}] S2 == [a : {ToString(10 + 10)}]
        IN x' = Len((CHOOSE r \in (CHOOSE s \in {S1, S2} : TRUE) : TRUE).a)
Inv == x \in {0, 2}",
        "INVARIANT Inv",
        pass,
        Tlc::Refused,
    );
    verify(
        r#"Sequences, FiniteSets
VARIABLE x
Init == x = Len(ToString(10 + 10)) - 2
Next == LET k1 == ToString(10 + 10) k2 == ToString(50 + 50)
            f1 == (k1 :> 1) @@ (k2 :> "ok") f2 == (k1 :> "bad") @@ (k2 :> "diff")
        IN x' = Cardinality({f1, f2})"#,
        "",
        Tlc::Successor(75, "next_evaluation", &[json!({"x":0})]),
        Tlc::Refused,
    );
}

#[test]
fn failed_constant_normalization_preserves_construction_order() {
    let want = Answer::passed((1, 2, 1));
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let tla = r#"---- MODULE M ----
EXTENDS TLC
VARIABLE x
Prior == [z1 |-> 0, a1 |-> 0]
ASSUME PrintT("a1" :> 1 @@ "z1" :> 1)
Init == x = 0 /\ LET p == "a1" :> 1 @@ "z1" :> 2
                 IN /\ PrintT(<<p, p :> 9>>)
                    /\ PrintT(ToString(p))
                    /\ PrintT(<<2>> :> 1 @@ <<1>> :> 2)
                    /\ PrintT(ToString(([a |-> 1] :> 2) @@ (<<1, 2>> :> 1)))
Next == x' = x
Inv == TRUE
===="#;
    let printing = want.printing(&[
        "[z1 |-> 1, a1 |-> 1]",
        "<<[z1 |-> 2, a1 |-> 1], ([a1 |-> 1, z1 |-> 2] :> 9)>>",
        r#""[a1 |-> 1, z1 |-> 2]""#,
        "(<<1>> :> 2 @@ <<2>> :> 1)",
        r#""([a |-> 1] :> 2 @@ <<1, 2>> :> 1)""#,
    ]);
    for (run, code, v) in check_every_run(tla, cfg, &[], &[]) {
        let at = format!("{run:?}");
        match run {
            Run::Interp | Run::AutoCold | Run::AutoWarm => assert_answer(&at, code, &v, &printing),
            Run::Jit | Run::JitCompact | Run::JitSpill | Run::Rustc => {
                crate::evaluation_order::assert_declined_after(
                    &at,
                    code,
                    &v,
                    Decline::Effects,
                    &["[z1 |-> 1, a1 |-> 1]"],
                );
            }
        }
    }
    for init in [
        r"PrintT(f) /\ x = 0",
        r"Print(f, 0) = 0 /\ x = 0",
        r"f = f /\ x = 0",
        r"f = (1 :> 1) \/ x = 0",
    ] {
        let tla = format!(
            "---- MODULE M ----\nEXTENDS TLC\nVARIABLE x\nf == ([a |-> 1] :> 2) @@ (<<1, 2>> :> 1)\nInit == {init}\nNext == x' = x\nInv == TRUE\n===="
        );
        for (run, code, v) in check_every_run(&tla, cfg, &[], &[]) {
            let at = format!("{init} {run:?}");
            let why = Decline::Receiver("merge the domains of");
            let want = Answer::error(75, "init_evaluation", (0, 0, 0), &[]);
            answer_or_declined(&at, run, code, &v, why, &want);
        }
    }
    fallback(
        r#"---- MODULE M ----
EXTENDS Naturals, TLC, FiniteSets
VARIABLE x
C == << (<<2>> :> 1) @@ (<<1>> :> 2), {1, "a"} >>
Init == x = ToString(C[1])
Next == x' = x
Inv == x = "(<<2>> :> 1 @@ <<1>> :> 2)"
===="#,
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANT Inv\n",
        want,
        DeclinedAt::Generation,
    );
}

/// A precision only cuts the text, so one of any size is answered, where a width pads to it.
/// TLC 2026.11.28 passes the precision
#[test]
fn excessive_format_precision_cuts_and_excessive_width_is_a_refusal() {
    let pass = Tlc::Passed((1, 2, 1));
    for (format, want) in [("%.2000000s", pass), ("%2000000s", Tlc::Refused)] {
        verify(
            &format!(
                r#"IOUtils
VARIABLE x
Init == x = 0
Next == x' = x
ASSUME IOExecTemplate(<<"/bin/true", "{format}">>, <<"x">>).exitValue = 0"#
            ),
            "",
            want,
            want,
        );
    }
}

#[test]
fn bag_string_keys_that_are_not_identifiers_print_as_functions() {
    let pass = Tlc::Passed((1, 2, 1));
    for assertion in [
        r#"ToString(("0" :> 1) (+) ("1" :> 2)) = "(\"0\" :> 1 @@ \"1\" :> 2)""#,
        r#"ToString(("0" :> 1) (+) ("0" :> 2)) = "(\"0\" :> 3)""#,
    ] {
        verify(
            &format!("Bags\nVARIABLE x\nInit == x = 0\nNext == x' = x\nASSUME {assertion}"),
            "",
            pass,
            pass,
        );
    }
    let tla = r#"---- MODULE M ----
EXTENDS Naturals, TLC, Bags
VARIABLE x
Init == x = (("0" :> 1) (+) ("1" :> 2))
Next == x' = x
Inv == x = <<>>
===="#;
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANT Inv\n";
    for (run, code, v) in check_every_run(tla, cfg, &[], &[]) {
        let trace = [json!({"x":{"0":1,"1":2}})];
        let report = assert_report(&format!("{run:?}"), code, v, &Tlc::Violated("Inv", &trace));
        assert_eq!(
            report["trace"][0]["tla"]["x"], r#"("1" :> 2 @@ "0" :> 1)"#,
            "{run:?}"
        );
    }
}

/// A function over 32 or more keys of several kinds holds them in TLC's order, which sorts
/// by size before kind, so TLC's binary search finds each key the way TLC does
#[test]
fn mixed_keys_are_searched_in_tlc_order() {
    let module = |inv: &str| {
        format!(
            r"---- MODULE M ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x \in {{0, 1}}
Next == UNCHANGED x
S == {{<<j>> : j \in 1..11}} \cup {{(5 :> j @@ 6 :> 0) : j \in 1..11}} \cup {{<<j, 0, 0>> : j \in 1..11}}
H == [k \in S |-> IF k \in {{<<5, 0, 0>>, <<6, 0, 0>>}} THEN 1 ELSE 0]
Inv == x # 0 \/ {inv}
====
"
        )
    };
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    for inv in [
        "H[<<5, 0, 0>>] = 0",
        "H[<<x + 5, 0, 0>>] = 0",
        "H[(5 :> 3 @@ 6 :> 0)] = 1",
    ] {
        fallback(
            &module(inv),
            cfg,
            Answer::violated_initially("Inv", &[json!({"x": "0"})]),
            DeclinedAt::Runner,
        );
    }
}

/// Two equal functions TLC holds apart, one in an order whose first key cannot compare
/// itself with the argument, keep apart through a selection, a tuple and an application, so
/// each state looks its key up as TLC does
#[test]
fn equal_functions_in_different_orders_keep_apart() {
    let module = |inv: &str| {
        format!(
            r"---- MODULE M ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x \in {{0, 1}}
Next == UNCHANGED x
Bad == [a |-> 1, b |-> 2] :> 0 @@ <<1>> :> 0
Good == [k \in {{<<1>>, [a |-> 1, b |-> 2]}} |-> 0]
Inv == {inv}
====
"
        )
    };
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    for lookup in [
        "(IF x = 0 THEN Bad ELSE Good)[<<1>>]",
        "(IF x = 0 THEN <<Bad>> ELSE <<Good>>)[1][<<1>>]",
        r"[i \in {0, 1} |-> IF i = 0 THEN Bad ELSE Good][x][<<1>>]",
    ] {
        // only the state that selects Bad fails
        let trace = [json!({"x":"0"})];
        for (skip, want) in [
            (0, Answer::passed((2, 4, 1))),
            (1, Answer::invariant_error(75, "Inv", (1, 2, 1), &trace)),
        ] {
            let inv = format!("x = {skip} \\/ {lookup} = 0");
            fallback(&module(&inv), cfg, want, DeclinedAt::Runner);
        }
    }
}

/// TLC sorts a set from the order it holds the members in, and a record only compares itself
/// with a tuple as the receiver of a smaller one's comparison, so whether the sort stops
/// depends on that order: `{[a |-> 0], <<0, 0>>}` passes and `{<<0, 0>>, [a |-> 0]}` raises,
/// as does the domain of a merge that holds the record first. A literal and a merged
/// function keep their construction order. A runtime set can lose that order, so the
/// generator refuses it when the order decides the result
#[test]
fn a_set_sort_follows_the_order_it_holds_members_in() {
    let module = |init: &str, inv: &str| {
        format!(
            "---- MODULE M ----\nEXTENDS Integers, Sequences, TLC\nVARIABLE x\nInit == {init}\nNext == UNCHANGED x\nInv == {inv}\n====\n"
        )
    };
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    for (inv, verdict) in [
        ("{[a |-> 0], <<0, 0>>} # {}", Verdict::Ok(1, 2)),
        ("{[a |-> 0], <<0, 0>>, <<1, 1>>} # {}", Verdict::Ok(1, 2)),
    ] {
        assert_verdict(inv, &module("x = 0", inv), cfg, &[], verdict);
    }
    let trace = [json!({"x":"0"})];
    for inv in [
        "{<<0, 0>>, [a |-> 0]} # {}",
        "{<<0, 0>>, [a |-> 0], <<1, 1>>} # {}",
    ] {
        fallback(
            &module("x = 0", inv),
            cfg,
            Answer::invariant_error(75, "Inv", (1, 1, 1), &trace),
            DeclinedAt::Generation,
        );
    }
    for (inv, tier0) in [
        ("{[a |-> x], <<x, 0>>} # {}", Verdict::Ok(2, 4)),
        ("{<<x, 0>>, [a |-> x]} # {}", Verdict::Error(75)),
        ("{[a |-> 0], <<x, 0>>} # {}", Verdict::Ok(2, 4)),
    ] {
        let tla = module(r"x \in {0, 1}", inv);
        assert_verdict_past(inv, &tla, cfg, &[], Verdict::Refused, tier0);
    }
    let inv = "DOMAIN (([a |-> 0] :> x) @@ (<<0, 0>> :> x)) # {}";
    fallback(
        &module(r"x \in {0, 1}", inv),
        cfg,
        Answer::invariant_error(75, "Inv", (1, 2, 1), &trace),
        DeclinedAt::Runner,
    );
}

/// Two functions with the same graph that TLC holds apart, one whose lookup of `<<1>>` asks
/// a record first and raises, one normalized so the tuple answers: a set built from either
/// keeps the one it was built from, so the function a quantifier or `CHOOSE` picks still
/// raises or answers as TLC's does
#[test]
fn sets_of_equal_functions_keep_each_ones_identity() {
    let module = |inv: &str| {
        format!(
            r"---- MODULE M ----
EXTENDS Naturals, CBOR, Sequences, TLC
VARIABLE x
Init == x \in {{0, 1}}
Next == UNCHANGED x
Bad == [a |-> 1, b |-> 2] :> 0 @@ <<1>> :> 0
Good == FromCBOR(<<217,128,232,130,130,162,97,97,1,97,98,2,0,130,129,1,0>>)
Inv == {inv}
====
"
        )
    };
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let pick = r"(CHOOSE f \in (IF x = 0 THEN {Bad} ELSE {Good}) : TRUE)[<<1>>] = 0";
    let every = r"\A f \in (IF x = 0 THEN {Bad} ELSE {Good}) : f[<<1>>] = 0";
    let trace = [json!({"x":"0"})];
    for expr in [pick, every] {
        fallback(
            &module(&format!("x = 1 => {expr}")),
            cfg,
            Answer::passed((2, 4, 1)),
            DeclinedAt::Generation,
        );
        fallback(
            &module(&format!("x = 0 => {expr}")),
            cfg,
            Answer::invariant_error(75, "Inv", (1, 2, 1), &trace),
            DeclinedAt::Generation,
        );
    }
}

/// A function a runtime value may be keeps the order it was built in and the error TLC's
/// lookup meets walking it, and an `IF` between two functions joins them entry by entry only
/// where TLC holds them alike apart from their images
#[test]
fn a_function_a_runtime_value_may_be_keeps_how_tlc_holds_it() {
    let module = |inv: &str| {
        format!(
            r"---- MODULE M ----
EXTENDS Naturals, CBOR, Sequences, TLC
VARIABLE x
Init == x \in {{0, 1}}
Next == UNCHANGED x
z == x
Bad == (<<>> :> z @@ [a |-> 1, b |-> 2] :> z) @@ (<<1>> :> z)
Good == FromCBOR(<<217,128,232,131,130,128,0,130,162,97,97,1,97,98,2,0,130,129,1,0>>)
Inv == {inv}
====
"
        )
    };
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let first = [json!({"x":"0"})];
    let second = [json!({"x":"1"})];
    let failed = Answer::invariant_error(75, "Inv", (1, 2, 1), &first);
    for inv in [
        r"x = 0 => (CHOOSE f \in {Bad} : TRUE)[<<1>>] = z",
        r"x = 0 => \A f \in {Bad} : f[<<1>>] = z",
        r"x = 1 \/ (CHOOSE f \in (IF x = 0 THEN {Bad} ELSE {0}) : TRUE)[<<1>>] = z",
    ] {
        fallback(&module(inv), cfg, failed, DeclinedAt::Runner);
    }
    fallback(
        &module("x = 0 => Good[<<1>>] = z"),
        cfg,
        Answer::passed((2, 4, 1)),
        DeclinedAt::Generation,
    );
    fallback(
        &module("Append(<<0>>, IF x = 0 THEN Bad ELSE Good)[2][<<1>>] = 0"),
        cfg,
        failed,
        DeclinedAt::Generation,
    );
    // the arms differ in how TLC holds them, so the generator selects between whole values,
    // which it cannot list here
    for inv in [
        r"Append(<<0>>, IF x = 0 THEN Good ELSE Bad)[2][<<1>>] = 0",
        r"[<<0, 0>> EXCEPT ![2] = IF x = 0 THEN Good ELSE Bad][2][<<1>>] = 0",
        r"(<<0>> \o <<IF x = 0 THEN Good ELSE Bad>>)[2][<<1>>] = 0",
    ] {
        fallback(
            &module(inv),
            cfg,
            Answer::invariant_error(75, "Inv", (2, 2, 1), &second),
            DeclinedAt::Generation,
        );
    }
}

/// A set inside another compares as TLC sorts it, wherever the comparison is made, and set
/// equality compares each pair of members it reaches, even a set's member with itself, and
/// none when the sizes differ
#[test]
fn nested_sets_compare_as_tlc_sorts_and_pairs_them() {
    let module = |inv: &str| {
        format!(
            r#"---- MODULE M ----
EXTENDS Naturals, FiniteSets, Functions
VARIABLE x
Init == x \in {{0, 1}}
Next == UNCHANGED x
Inv == {inv}
====
"#
        )
    };
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let trace = [json!({"x": "0"})];
    // TLC counts two states generated where the invariant compares the sets, and one where
    // Cardinality does
    for (inv, generated) in [
        (r#"Cardinality({1..1, {1, "a"}}) = 2"#, 1),
        (r#"{[a |-> {1, "a"}], [a |-> {1}]} # {}"#, 2),
        (r#"{[a |-> {1, "a"}], [a |-> {1, "a"}]} # {}"#, 2),
        (r#"{<<{1, "a"}>>, <<{1}>>} # {}"#, 2),
        (r#"Cardinality({{1, "a"}, {1}}) = 2"#, 1),
        (r#"{{1, "a"}} = {{1, "a"}}"#, 2),
    ] {
        assert_verdict_declined(
            inv,
            &module(inv),
            cfg,
            Decline::Incomparable,
            Answer::invariant_error(75, "Inv", (1, generated, 1), &trace),
        );
    }
    let injective = r#"IsInjective(<<{1, "a"}, {1}>>)"#;
    assert_verdict_declined(
        injective,
        &module(injective),
        cfg,
        Decline::Incomparable,
        Answer::invariant_error(75, "Inv", (1, 1, 1), &trace),
    );
    // the interned arena would sort `{x, "a"}` as it builds it, which TLC does only where it
    // compares it, so the generator refuses
    for (inv, tier0) in [
        (r#"LET s == {{x, "a"}} IN s = s"#, Verdict::Error(75)),
        (r#"LET s == {{x, "a"}} IN s # {}"#, Verdict::Ok(2, 4)),
    ] {
        assert_verdict_past(inv, &module(inv), cfg, &[], Verdict::Refused, tier0);
    }
}

/// TLC compares the keys of two functions as it compares any values, so a key that holds a set it
/// cannot sort ends the comparison, even of a function with itself. Checked with TLC 2026.11.28
#[test]
fn a_function_with_a_key_tlc_cannot_sort_does_not_equal_itself() {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let both = [json!({"x": "0"}), json!({"x": "1"})];
    for (inv, fails) in [
        (
            r"[i \in {{x, TRUE}} |-> 1] = [i \in {{x, TRUE}} |-> 1]",
            true,
        ),
        (
            r"[i \in {{x, TRUE}} |-> 1] \in {[i \in {{x, TRUE}} |-> 1]}",
            true,
        ),
        ("(<<{x, TRUE}>> :> 1) = (<<{x, TRUE}>> :> 1)", true),
        ("LET b == SetToBag({{x, TRUE}}) IN b = b", true),
        ("LET b == SetToBag({{x, 2}}) IN b = b", false),
        // the sizes differ, so no key is compared
        (r"[i \in {{x, TRUE}} |-> 1] # <<>>", false),
    ] {
        let tla = format!(
            "---- MODULE M ----\nEXTENDS Integers, TLC, Bags\nVARIABLE x\nInit == x = 0\n\
             Next == x = 0 /\\ x' = 1\nInv == x = 0 \\/ ({inv})\n====\n"
        );
        let want = match fails {
            true => Answer::invariant_error(76, "Inv", (2, 2, 2), &both),
            false => Answer::passed((2, 2, 2)),
        };
        for (run, code, v) in check_every_run(&tla, cfg, &[], &[]) {
            assert_answer(&format!("{run:?} {inv}"), code, &v, &want);
        }
    }
}

/// Arena operations TLC answers but the compiled models cannot: TLC holds `1 :> 1` as the
/// tuple `<<1>>` it equals and orders it against `0 :> 1` by converting either receiver, and
/// finds `{(0 :> 1 @@ 1 :> 2)}` unequal to `{<<1, 2>>}` the same way, while the value core keeps
/// tuples and other functions in sorts it does not prove comparable; and TLC compares a
/// `SUBSET` of 21 members without listing it, which compiled runs bound before listing. The
/// compiled code must give no verdict rather than TLC's evaluation error, and the default
/// backend hands the check to the interpreter. Each case holds TLC 2026.11.28's answer
/// (`-workers 1`)
#[test]
fn an_arena_operation_with_no_proven_answer_gives_no_verdict() {
    let spec = |steps: u32, next: &str, inv: &str| {
        format!(
            r"---- MODULE M ----
EXTENDS Naturals, FiniteSets, TLC
VARIABLE s, n
Init == s = {{}} /\ n = 0
Next == /\ n < {steps}
        /\ n' = n + 1
        /\ s' = s \cup {{{next}}}
Inv == {inv}
===="
        )
    };
    let cases = [
        // a union the value core declines
        (
            spec(3, "(n :> 1)", "Cardinality(s) >= 0"),
            (4, 4, 4),
            "runner",
        ),
        // an equality the value core declines
        (
            spec(1, "(n :> 1 @@ (n + 1) :> 2)", "s # {<<1, 2>>}"),
            (2, 2, 2),
            "runner",
        ),
        // a compiled set-charge stop: compiled code traps before listing SUBSET past -maxSetSize
        (
            spec(
                21,
                "((n + 10) :> 1)",
                r"LET p == SUBSET s IN \E q \in {p} : q # {}",
            ),
            (22, 22, 22),
            "runner",
        ),
    ];
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    // the two functions alone differ by their first keys, which every backend can tell
    let told = spec(1, "(n :> 1 @@ (n + 1) :> 2)", r"\A f \in s : f # <<1, 2>>");
    for (run, code, v) in check_every_run(&told, cfg, &[], &[]) {
        assert_report(&format!("{run:?} {told}"), code, v, &Tlc::Passed((2, 2, 2)));
    }
    for (tla, counts, stop_kind) in &cases {
        for (run, code, v) in check_every_run(tla, cfg, &[], &[]) {
            let at = format!("{run:?} {tla}");
            let want = match run {
                Run::Interp | Run::AutoCold | Run::AutoWarm => Tlc::Passed(*counts),
                Run::Jit | Run::JitCompact | Run::JitSpill | Run::Rustc => Tlc::Stopped(stop_kind),
            };
            let report = assert_report(&at, code, v, &want);
            if matches!(want, Tlc::Stopped(_)) {
                assert!(
                    report["stats"].is_null() && report["violation"].is_null(),
                    "{at}"
                );
                if *stop_kind == "runner" {
                    assert_eq!(report["error"]["reason"], "unsettled", "{at}");
                    assert!(report["trace"].is_null(), "{at}");
                }
            }
        }
    }
}

/// The generated code may meet an arena comparison TLC never makes: on a key whose domain bit
/// it then masks, or on the placeholder a failed operation leaves before that failure is
/// raised. Such a comparison must leave TLC's verdict alone, and a comparison of kinds TLC
/// never compares, such as a function against a string, is TLC's error on every backend.
/// Each case holds TLC 2026.11.28's answer (`-workers 1`)
#[test]
fn a_comparison_tlc_never_makes_keeps_its_verdict() {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let passed = Answer::passed((6, 6, 3));
    let trace = [json!({"n": 0, "s": []}), json!({"n": 1, "s": [{"2": 1}]})];
    // both nested layouts exceed the compiler's checked bit width
    for tla in [
        // `n` is never 1, so TLC never compares `s` with the domain key's `0`
        r"---- MODULE M ----
EXTENDS Naturals, TLC
VARIABLE n, s, m
Init == n \in {0, 2} /\ m = 0 /\ s = {}
Next == m < 2 /\ m' = m + 1 /\ n' = (IF n = 0 THEN 2 ELSE 0) /\ s' = {s}
Inv == [(<<1, 0>> :> 5) EXCEPT ![<<n, s>>] = 6] = (<<1, 0>> :> 5)
====",
        // where `b` holds, `0` is no key of `f`, so TLC never compares `"a"` with it
        r#"---- MODULE M ----
EXTENDS Naturals, TLC
VARIABLE b, f, s, m
Init == b \in {TRUE, FALSE} /\ f = (IF b THEN ("a" :> 1) ELSE (0 :> 1)) /\ m = 0 /\ s = {}
Next == m < 2 /\ m' = m + 1 /\ b' = b /\ f' = f /\ s' = s \cup {("a" :> s)}
Inv == b => \A g \in s : \A k \in DOMAIN g : [f EXCEPT ![k] = 3]["a"] = 3
===="#,
    ] {
        fallback(tla, cfg, passed, DeclinedAt::Generation);
    }
    // a function against a string fails whichever is the receiver
    let tla = r#"---- MODULE M ----
EXTENDS Naturals, TLC
VARIABLE s, n
Init == s = {} /\ n = 0
Next == n < 2 /\ n' = n + 1 /\ s' = s \cup {((n + 2) :> 1)}
Inv == \A f \in s : f # "a"
===="#;
    for (run, code, v) in check_every_run(tla, cfg, &[], &[]) {
        assert_report(
            &format!("{run:?} {tla}"),
            code,
            v,
            &Tlc::InvEvaluation(&trace),
        );
    }
}

/// `SetOfFcnsValue.member` asks the required domain whether it equals the domain of a function
/// it lists, so a record there stops on a tuple key while a tuple there is only unequal to a
/// record key. Each case holds TLC 2026.11.28's answer (`-workers 1`); a domain whose members
/// are known only at run time may meet keys of either form, which the compiled models refuse
#[test]
fn a_function_set_asks_its_domain_about_the_function_keys() {
    let defs = "Sequences
VARIABLE x
Init == x = 0
Next == x' = x
R == [a |-> x + 1]
T == <<x, 2>>";
    let violated = [json!({"x": 0})];
    let pass = Tlc::Passed((1, 2, 1));
    let trace = [json!({"x": "0"})];
    for (inv, tlc) in [
        (
            r"(T :> 1) \in [{[a |-> 1]} -> {1}]",
            Answer::invariant_error(75, "Inv", (1, 1, 1), &trace),
        ),
        (
            r"(R :> 1) \in [{<<0, 2>>} -> {1}]",
            Answer::violated_initially("Inv", &trace),
        ),
    ] {
        verify_declined(
            &format!("{defs}\nInv == {inv}"),
            "INVARIANT Inv",
            tlc,
            Decline::Receiver("check equality of"),
        );
    }
    for (inv, tlc) in [
        (r"(T :> 1) \in [{<<0, 2>>} -> {1}]", pass),
        (r"(R :> 1) \in [{[a |-> 1]} -> {1}]", pass),
        (r"(T :> 1) \in [{R} -> {1}]", Tlc::Evaluation),
        (
            r"(R :> 1) \in [{T} -> {1}]",
            Tlc::Violated("Inv", &violated),
        ),
    ] {
        verify(&format!("{defs}\nInv == {inv}"), "INVARIANT Inv", tlc, tlc);
    }
}

/// Probing a set or function whose members or keys share the probe's outer kind must not
/// inspect the container as if it were a member: non-clashing probes decline on forced
/// compiled backends and return TLC's answer under the default backend, while true
/// top-level kind clashes still raise TLC's evaluation error on every backend
#[test]
fn probes_never_pair_member_sort_with_container_value() {
    let defs = "VARIABLE x\nInit == x = 0\nNext == x' = x";
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANT Inv\n";
    let trace = [json!({"x": "0"})];
    let violated = Answer::violated_initially("Inv", &trace);
    let passed = Answer::passed((1, 2, 1));
    let inv_err = Answer::invariant_error(75, "Inv", (1, 1, 1), &trace);

    for (inv, why, want) in [
        (
            r#"x = 1 \/ ({1, 2} \in {{"a"}, {"b"}})"#,
            Decline::Receiver("check equality of"),
            violated,
        ),
        (
            r#"x = 1 \/ ({{1}, {2}} \in {{{"a"}}})"#,
            Decline::Receiver("check equality of"),
            violated,
        ),
        (
            r#"x = 1 \/ ({1, 2} \in {{}, {"a"}})"#,
            Decline::Receiver("check equality of"),
            violated,
        ),
        (
            r#"x = 1 \/ ((0 :> "a") \in {(1 :> 2)})"#,
            Decline::Receiver("check equality of"),
            violated,
        ),
        (
            r#"x = 0 => [((0 :> 10) :> "ok") EXCEPT ![(2 :> "bad")] = "z"] = ((0 :> 10) :> "ok")"#,
            Decline::Receiver("EXCEPT"),
            passed,
        ),
        (
            r#"x = 0 => ((0 :> 10) :> "ok")[(2 :> "bad")] = "ok""#,
            Decline::Receiver("function application"),
            inv_err,
        ),
    ] {
        let tla =
            format!("---- MODULE M ----\nEXTENDS Naturals, TLC\n{defs}\nInv == {inv}\n====\n");
        for (run, code, v) in check_every_run(&tla, cfg, &[], &[]) {
            answer_or_declined(&format!("{run:?} {inv}"), run, code, &v, why, &want);
        }
    }

    // true top-level kind clashes classify as TLC evaluation errors rather than receiver declines
    for inv in [
        r#"x = 0 => 1 \in {"a"}"#,
        r"x = 0 => {1} \in {1}",
        r#"x = 0 => [((0 :> 10) :> "ok") EXCEPT ![1] = "z"] = ((0 :> 10) :> "ok")"#,
    ] {
        let tla =
            format!("---- MODULE M ----\nEXTENDS Naturals, TLC\n{defs}\nInv == {inv}\n====\n");
        for (run, code, v) in check_every_run(&tla, cfg, &[], &[]) {
            let at = format!("{run:?} {inv}");
            assert_answer(&at, code, &v, &inv_err);
        }
    }

    // runtime arena probe over a state-held set whose length matches the probe's: declines
    // cleanly on compiled runners (never a false TLC KindClash) and matches TLC under auto/interp
    let runtime_set_probe = r#"---- MODULE M ----
EXTENDS Naturals, TLC
VARIABLE s, n
Init == s = {{"a"}, {"b"}} /\ n = 0
Next == n < 1 /\ n' = n + 1 /\ s' = s \cup {{"c"}}
Inv == ~({1, 2} \in s)
===="#;
    for (run, code, v) in check_every_run(runtime_set_probe, cfg, &[], &[]) {
        let at = format!("{run:?} runtime set probe");
        match run {
            Run::Interp | Run::AutoCold | Run::AutoWarm => {
                assert_report(&at, code, v, &Tlc::Passed((2, 2, 2)));
            }
            Run::Jit | Run::JitCompact | Run::JitSpill | Run::Rustc => {
                let report = assert_report(&at, code, v, &Tlc::Stopped("runner"));
                assert_eq!(report["error"]["reason"], "unsettled", "{at}: {report}");
                let msg = report["error"]["message"].as_str().unwrap_or_default();
                assert!(
                    msg.contains("the value core declined an operation: cannot test membership of"),
                    "{at}: {report}"
                );
                assert!(
                    report["stats"].is_null()
                        && report["trace"].is_null()
                        && report["violation"].is_null(),
                    "{at}"
                );
            }
        }
    }

    // default auto mode with a compiled-only storage flag (`--compact`) must keep the runner's
    // `unsettled` reason instead of downgrading it to `unsupported` via the interpreter gate
    let dir = tempfile::tempdir().expect("tempdir");
    let (tla_path, cfg_path) = crate::support::write_spec(dir.path(), "M", runtime_set_probe, cfg);
    let out = crate::harness::run(&[
        "check",
        crate::support::arg(&tla_path),
        crate::support::arg(&cfg_path),
        "--cpu",
        "--compact",
        "1024",
        "--json",
    ]);
    let report = crate::harness::json(&out);
    assert_eq!(out.status.code(), Some(1), "auto --compact: {report}");
    assert_eq!(report["result"], "stopped", "auto --compact: {report}");
    assert_eq!(
        report["error"]["reason"], "unsettled",
        "auto --compact: {report}"
    );
    assert!(
        report["stats"].is_null() && report["trace"].is_null() && report["violation"].is_null(),
        "auto --compact: {report}"
    );

    // runtime arena true kind clash (`1 \in {"a"}`) still raises TLC's evaluation error on
    // every backend once `s` becomes nonempty
    let runtime_clash = r#"---- MODULE M ----
EXTENDS Naturals, TLC
VARIABLE s, n
Init == s = {} /\ n = 0
Next == n < 1 /\ n' = n + 1 /\ s' = s \cup {"a"}
Inv == ~(1 \in s)
===="#;
    let rt_trace = [
        json!({"n": "0", "s": "{}"}),
        json!({"n": "1", "s": "{\"a\"}"}),
    ];
    let rt_err = Answer::invariant_error(76, "Inv", (2, 2, 2), &rt_trace);
    for (run, code, v) in check_every_run(runtime_clash, cfg, &[], &[]) {
        assert_answer(&format!("{run:?} runtime clash"), code, &v, &rt_err);
    }
}
