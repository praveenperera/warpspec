//! Sets of the standard modules (`Nat`, `Int`, `STRING`, `Seq(S)` and TLC's `Any`) as values:
//! membership, equality with one another and with other values, and `ToString`, against TLC's
//! verdicts, counts and errors

#[path = "support/harness.rs"]
mod harness;

use harness::{counts, json, run};

/// Checks the invariant `inv` over the states `x = 0`, `x = 1` and `x = 2`, where `U` is a
/// model value with no type of its own and `a_A` has one, on every engine and storage
fn answers(name: &str, inv: &str, exit: i64, want: (u64, u64, u64)) {
    let tmp = tempfile::tempdir().unwrap();
    let spec = tmp.path().join(format!("{name}.tla"));
    let body = format!(
        "---- MODULE {name} ----\nEXTENDS Integers, Sequences, FiniteSets, TLC\n\
         CONSTANTS U, a_A\nVARIABLE x\nInit == x = 0\nNext == x < 2 /\\ x' = x + 1\n\
         Inv == {inv}\n====\n"
    );
    std::fs::write(&spec, body).unwrap();
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n\
               CONSTANTS U = U a_A = a_A\n";
    std::fs::write(spec.with_extension("cfg"), cfg).unwrap();
    let spec = spec.to_str().unwrap();
    let spill = tmp.path().join("spill");
    let spill = ["--compact", "1024", "--spill", spill.to_str().unwrap()];
    for (backend, storage) in [
        ("interp", &[][..]),
        ("jit", &[]),
        ("jit", &["--compact", "1024"]),
        ("jit", &spill),
    ] {
        let args = ["check", spec, "--cpu", "--json", "--threads", "1"];
        let v = json(&run(
            &[&args[..], &["--cpu-backend", backend], storage].concat()
        ));
        let at = format!("{inv} on {backend} {storage:?}");
        assert_eq!(v["exit_code"], exit, "{at}: {v}");
        assert_eq!(counts(&v), want, "{at}: {v}");
    }
}

#[test]
fn members_and_equality_answer() {
    for inv in [
        r"x \in Any /\ U \in Any /\ a_A \in Any /\ {x} \in Any",
        r"LET A == Any IN <<x>> \in A",
        r"<<x, U>> \in Any \X Any",
        r"[a |-> x] \in [a : Any]",
        r"[i \in {1} |-> x] \in [{1} -> Any]",
        r"{x, 5} \subseteq Any",
        r"{x, U} \in SUBSET Any",
        r"x \notin Any \ {x}",
        r"<<a_A>> \in {<<Any>>, <<a_A>>, 0}",
        r"U \notin {Nat, 1}",
        r"<<U>> \notin {<<Nat>>, <<Int>>}",
        r"Any # U /\ U # Any",
        r"Any # a_A",
        r"(Nat = Nat) /\ (Nat # Int) /\ (STRING = STRING)",
        r"Seq(Nat) = Seq(Nat) /\ Seq(Nat) # Seq(Int)",
        r"IF x = 1 THEN Any # U ELSE Nat # Int",
        r"(IF x = 1 THEN U ELSE a_A) \in Any",
        r"U \notin {Nat, 1} /\ <<x, [a |-> U]>> \notin {<<0, [a |-> Nat]>>}",
    ] {
        answers("Holds", inv, 0, (3, 3, 3));
    }
}

/// A string the search makes is in `STRING` though startup never saw it. A value of another kind
/// is an error, and a model value with no type is no member
#[test]
fn a_string_made_in_the_search_is_in_strings() {
    let made = r#"IF x < 2 THEN "m" \o ToString(x + 70) ELSE "#;
    for inv in [
        format!("({made} U) \\in STRING \\/ x = 2"),
        format!("({made} U) \\notin STRING \\/ x < 2"),
        format!(r#"<<{made} "q">> \in Seq(STRING)"#),
        format!(r#"[a |-> {made} "q"] \in [a : STRING]"#),
    ] {
        answers("Made", &inv, 0, (3, 3, 3));
    }
    answers("Kind", &format!("({made} 5) \\in STRING"), 76, (3, 3, 3));
}

/// TLC evaluates the invariant without an error in `x = 0` and fails in `x = 1`
#[test]
fn comparisons_tlc_refuses_fail() {
    for inv in [
        r"x = 0 \/ a_A # Any",
        r"x = 0 \/ a_A = Nat",
        r"x = 0 \/ x = Any",
        r"x = 0 \/ Any = x",
        r"x = 0 \/ {x} = Nat",
        r"x = 0 \/ x \in {Nat}",
        r"x = 0 \/ Any = Any",
        r"x = 0 \/ Nat = STRING",
        r"x = 0 \/ STRING # Int",
        r"x = 0 \/ Seq(Nat) = Nat",
        r"x = 0 \/ <<Any>> # <<Nat>>",
        r"x = 0 \/ Any \in {Any}",
    ] {
        answers("Fails", inv, 76, (2, 2, 2));
    }
}

/// A scalar with few possible values has few texts, which startup knows
#[test]
fn to_string_of_a_scalar_answers() {
    for inv in [
        r#"ToString(x) \in {"0", "1", "2"}"#,
        r#"ToString(x - 1) \in {"-1", "0", "1"}"#,
        r#"ToString(x = 1) \in {"TRUE", "FALSE"}"#,
        r#"ToString(IF x = 1 THEN "a" ELSE "b") \in {"\"a\"", "\"b\""}"#,
        r#"ToString(IF x = 1 THEN U ELSE 1) \in {"U", "1"}"#,
        r#"<<ToString(x), {ToString(x)}>> \in {<<s, {s}>> : s \in {"0", "1", "2"}}"#,
    ] {
        answers("Text", inv, 0, (3, 3, 3));
    }
    answers("Text", r#"ToString(x) # "1""#, 12, (2, 2, 2));
}

/// TLC asks the parts of a set of functions, records or tuples in order whether they are empty,
/// so an infinite part beside an empty one is never listed
#[test]
fn an_empty_part_makes_a_set_finite() {
    for inv in [
        r"[{} -> Nat] = {<<>>} /\ [Nat -> {}] = {}",
        r"[a : {}, b : Nat] = {} /\ [a : Nat, b : {}] = {}",
        r"{} \X Nat = {} /\ STRING \X {} = {}",
        r"[a : x + 1 .. x, b : Int] = {} /\ [x + 1 .. x -> Seq({x})] = {<<>>}",
        r"Cardinality([1..2 -> [a : {}, b : Nat]]) = 0",
        r"[a : [1..2 -> Nat], b : {y \in {x} : y > 5}] = {}",
        r"<<[{} -> Nat]>>[1] = {[i \in {} |-> x]}",
    ] {
        answers("EmptyPart", inv, 0, (3, 3, 3));
    }
}
