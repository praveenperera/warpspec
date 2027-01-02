//! Where the calls of a recursive definition end: a call whose argument is known is written out
//! until its body needs no further one, which the keys a value may have decide as often as a
//! test of its length does

#[path = "support/parity.rs"]
mod parity;

use parity::{Case, End, on_checker_stack};

const CFG: &str = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";

/// Functions over `0..n - 1` for each `n` up to 5, compared from their first key on
fn compared(name: &str, body: &str, next: &str) -> Case {
    Case::new(
        name,
        &format!(
            r"EXTENDS Naturals, Sequences, FiniteSets
VARIABLES a, b, r
All == UNION {{IF n = 0 THEN {{<<>>}} ELSE [0..n - 1 -> 0..1] : n \in 0..5}}
Len0(s) == IF s = <<>> THEN 0 ELSE Cardinality(DOMAIN s)
s \preceq t ==
  LET n == Len0(s)
      m == Len0(t)
      RECURSIVE Leq(_, _, _)
      Leq(x, y, i) == {body}
  IN Leq(s, t, 0)
Init == a \in All /\ b = <<>> /\ r = TRUE
Next == r /\ b' \in {{<<>>, [i \in 0..1 |-> 1], [i \in 0..3 |-> i % 2]}} /\ r' = {next} /\ UNCHANGED a"
        ),
        CFG,
    )
}

const LEQ: &str = r"CASE i = n \/ i = m -> n <= m
                       [] x[i] < y[i] -> TRUE
                       [] x[i] > y[i] -> FALSE
                       [] OTHER -> Leq(x, y, i + 1)";

/// No test of `i` against a length known only at run time ends the calls, and no key past the
/// last of the longest function is in a domain
#[test]
fn calls_end_past_the_last_key_any_value_has() {
    on_checker_stack(|| {
        compared("Lengths", LEQ, r"(a \preceq b')").compiles(End::Pass, (251, 468, 2));
    });
}

/// A call one past the end of the function a run holds is TLC's error there, whether some longer
/// function has the key or none has
#[test]
fn a_call_past_the_end_fails_as_it_does_in_tlc() {
    on_checker_stack(|| {
        let past = LEQ.replace(r"i = n \/ i = m", "i = m");
        compared("PastEnd", &past, r"(a \preceq b')").compiles(End::NextError, (63, 64, 1));
        compared("PastAll", LEQ, r"(a = <<>> \/ a[7] = 1 \/ a \preceq b')")
            .compiles(End::NextError, (65, 66, 2));
        compared(
            "Guarded",
            LEQ,
            r"(IF 7 \in DOMAIN a THEN a[7] = 1 ELSE a \preceq b')",
        )
        .compiles(End::Pass, (251, 468, 2));
    });
}

/// Ranges that only touch or hold a gap say nothing, and no range says what TLC makes of a
/// member of another kind
#[test]
fn a_member_in_reach_of_the_range_is_tested_when_it_runs() {
    on_checker_stack(|| {
        Case::new(
            "Reach",
            r#"EXTENDS Integers
VARIABLES s, n, m
Init == s = {} /\ n = 0 /\ m = 0
Next == \/ \E i \in {-3, 0, 4} : s' = s \cup {i} /\ UNCHANGED <<n, m>>
        \/ n < 6 /\ n' = n + 1 /\ UNCHANGED s
           /\ m' = (IF 4 \in s THEN 1 ELSE 0) + (IF 5 \in s THEN 2 ELSE 0)
                 + (IF n - 3 \in s THEN 4 ELSE 0) + (IF n + 5 \in s THEN 8 ELSE 0)
                 + (IF -3 \in s THEN 16 ELSE 0) + (IF -4 \in s THEN 32 ELSE 0)"#,
            CFG,
        )
        .compiles(End::Pass, (125, 483, 10));
        Case::new(
            "OtherKind",
            r#"EXTENDS Integers
VARIABLES s, n
Init == s = {} /\ n = 0
Next == n < 3 /\ n' = n + 1 /\ s' = s \cup {n} /\ (n < 2 \/ "a" \notin s)"#,
            CFG,
        )
        .compiles(End::NextError, (3, 3, 3));
    });
}
