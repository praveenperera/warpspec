//! Where the calls of a recursive definition end: a call whose argument is known is written out
//! until its body needs no further one, which the keys a value may have decide as often as a
//! test of its length does

#[path = "support/parity.rs"]
mod parity;

use parity::{Case, Decline, End, on_checker_stack};
use warpspec_gen::pipeline::TrapReason;
use warpspec_gen::pipeline::schema::Bounds;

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

/// The specifications that walk data and split a tree
#[test]
fn the_values_of_all_calls_bound_how_deep_they_go() {
    on_checker_stack(|| {
        Case::regress("RecDataWalk", "RecDataWalk").compiles(End::Pass, (36, 469, 3));
        Case::regress("RecTreeSplit", "RecTreeSplit").compiles(End::Pass, (27, 38, 16));
    });
}

/// A step that gives `y` what `value` computes from `x`, for the definitions `defs`
fn stepped(name: &str, defs: &str, value: &str) -> Case {
    Case::new(
        name,
        &format!(
            r"EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLES x, y
{defs}
Init == x = 0 /\ y = 0
Next == x < 6 /\ x' = x + 1 /\ y' = {value}"
        ),
        CFG,
    )
}

/// An argument that one definition passes on and another changes is not the same at each call
#[test]
fn definitions_that_call_each_other_are_planned_together() {
    on_checker_stack(|| {
        stepped(
            "InLet",
            "",
            r"LET RECURSIVE Even(_), Odd(_)
      Even(n) == IF n = 0 THEN 1 ELSE Odd(n - 1)
      Odd(n) == IF n = 0 THEN 0 ELSE Even(n - 1)
  IN Even(x)",
        )
        .compiles(End::Pass, (7, 7, 7));
        stepped(
            "ThroughHelper",
            r"RECURSIVE Down(_, _)
Helper(k, n) == k + Down(k, n)
Down(k, n) == IF n <= 0 THEN 0 ELSE Helper(k, n - 2)",
            "Down(3, x)",
        )
        .compiles(End::Pass, (7, 7, 7));
        stepped(
            "Swapped",
            r"RECURSIVE A(_, _), B(_, _)
A(m, n) == IF m <= 0 THEN n ELSE B(n, m - 1)
B(m, n) == IF n <= 0 THEN m ELSE A(n - 1, m)",
            "A(x, 2)",
        )
        .compiles(End::Pass, (7, 7, 7));
    });
}

/// Later calls may take values the first cannot
#[test]
fn calls_whose_argument_grows_are_counted_from_all_of_them() {
    on_checker_stack(|| {
        Case::new(
            "Grows",
            r"EXTENDS Integers
VARIABLES x, y, f
RECURSIVE Up(_, _)
Up(g, n) == IF n >= 9 THEN n ELSE Up(g, g[n])
Init == x = 0 /\ y = 0 /\ f = [i \in 0..8 |-> i + 1]
Next == x < 6 /\ x' = x + 1 /\ f' = [f EXCEPT ![x] = x + 2] /\ y' = Up(f, x % 2)",
            CFG,
        )
        .compiles(End::Pass, (7, 7, 7));
    });
}

/// The first call needs no bound: its body may end before it calls itself
#[test]
fn a_call_no_form_bounds_is_entered_once() {
    on_checker_stack(|| {
        Case::new(
            "EndsFirst",
            r"EXTENDS Integers
VARIABLE x
RECURSIVE F(_)
F(n) == IF n % 7 = 0 THEN n ELSE F(n - 1)
Init == x = 7
Next == x' = F(x * x) % 49",
            CFG,
        )
        .compiles(End::Pass, (2, 3, 2));
        stepped(
            "GoesDeeper",
            r"RECURSIVE G(_)
G(n) == IF n = 12 THEN 0 ELSE G(n + 1)",
            "(IF x = 3 THEN G(x) ELSE y)",
        )
        .compiles(End::Pass, (7, 7, 7));
    });
}

/// A branch that applies a sequence to a key it never has holds TLC's error alone. The domain
/// of the sequence, one test for each length it may have, is not built to find that out
#[test]
fn a_key_out_of_reach_builds_no_domain() {
    on_checker_stack(|| {
        let spec = |name: &str, step: usize| {
            // `c` walks the multiples of 100 alone when it steps by 100
            let terms: Vec<String> = (1..400)
                .filter(|k| k % 100 != 0)
                .map(|k| format!("(IF c = {k} THEN s[0] ELSE {k})"))
                .collect();
            Case::new(
                name,
                &format!(
                    "EXTENDS Integers, Sequences\nVARIABLES c, s, r\n\
                     Init == c = 0 /\\ s = <<>> /\\ r = 0\n\
                     Next == c' = (c + {step}) % 400 /\\ s' = [i \\in 1..(c % 50) |-> i + c]\n\
                     \x20 /\\ r' = {}",
                    terms.join(" + ")
                ),
                CFG,
            )
        };
        spec("NeverReached", 100).compiles(End::Pass, (5, 6, 5));
        spec("Reached", 3).compiles(End::NextError, (2, 2, 2));
    });
}

/// The calls of a body that makes two double at each level, and the values its arguments may
/// have allow more levels than any run needs. The program that outgrows the compiler goes as
/// deep as the first call allows
#[test]
fn a_body_that_calls_itself_twice_is_unfolded_less_deep() {
    on_checker_stack(|| {
        let spec = |name: &str, defs: &str, most: usize, value: &str| {
            Case::new(
                name,
                &format!(
                    "EXTENDS Integers\nVARIABLES n, y\n{defs}\nInit == n = 0 /\\ y = 0\n\
                     Next == n < {most} /\\ n' = n + 1 /\\ y' = {value}"
                ),
                CFG,
            )
        };
        spec(
            "TwoCalls",
            r"RECURSIVE F(_, _)
F(a, b) == IF a = 0 THEN b ELSE IF b = 0 THEN F(a - 1, n % 3) ELSE F(a, b - 1)",
            4,
            "F(n % 3, n % 2)",
        )
        .compiles(End::Pass, (5, 5, 5));
        spec(
            "Ackermann",
            r"RECURSIVE A(_, _)
A(m, k) == IF m = 0 THEN k + 1 ELSE IF k = 0 THEN A(m - 1, 1) ELSE A(m - 1, A(m, k - 1))",
            2,
            "A(n, 1)",
        )
        .compiles(End::Pass, (3, 3, 3));
    });
}

/// A sequence that is always empty has no key. A branch decided when the model is compiled
/// that applies it is TLC's error, whatever the sort of the entries it never has
#[test]
fn an_empty_sequence_has_no_key() {
    on_checker_stack(|| {
        Case::new(
            "AlwaysEmpty",
            r"EXTENDS Integers, Sequences
VARIABLES c, t, q
Init == c = 0 /\ t = {1} /\ q = <<>>
Next == /\ c < 3 /\ t' = (IF c > 1 THEN {} ELSE t) /\ q' = (IF c > 0 THEN <<c>> ELSE <<>>)
        /\ c' = IF 0 \in t THEN c + 1 ELSE q[0] + 1",
            CFG,
        )
        .compiles(End::NextError, (1, 1, 1));
    });
}

/// A call on known arguments is evaluated in stages past the depth the compiler unfolds to. Its
/// value, an error of a call far down and a definition used more than once are as TLC's
#[test]
fn a_deep_call_on_known_arguments_is_evaluated() {
    on_checker_stack(|| {
        Case::regress("DeepRecursion", "DeepRecursion").compiles(End::Pass, (1, 2, 1));
        stepped(
            "DeepFunction",
            r"f[n \in 0..900] == IF n < 2 THEN n ELSE (f[n - 1] + 3) % 101
RECURSIVE Sum(_)
Sum(n) == IF n = 0 THEN 0 ELSE (n + Sum(n - 1)) % 1009",
            r"IF Sum(1000) = 46 /\ Sum(900) # 46 /\ f[700] = 75 THEN x ELSE x + 100",
        )
        .compiles(End::Pass, (7, 7, 7));
        Case::new(
            "DeepFault",
            r"EXTENDS Integers
RECURSIVE Sum(_)
Sum(n) == IF n = 7 THEN 1 \div (n - 7) ELSE n + Sum(n - 1)
VARIABLE x
Init == x = 0
Next == x < 5 /\ x' = x + 1 /\ (x = 3 => Sum(900) > 0)",
            CFG,
        )
        .compiles(End::NextError, (4, 4, 4));
    });
}

/// A definition that calls itself without an end is not taken for one that ends, however it is
/// evaluated
#[test]
fn a_call_that_never_ends_has_no_value() {
    on_checker_stack(|| {
        stepped(
            "Endless",
            r"RECURSIVE Up(_)
Up(n) == IF n < 0 THEN 1 ELSE Up(n + 1)",
            "Up(3)",
        )
        .refused(Decline::Recursion);
    });
}

/// A few values known only at run time are told apart before the recursion they begin, which
/// goes deeper than the compiler unfolds
#[test]
fn a_deep_call_is_split_by_the_few_values_it_starts_at() {
    on_checker_stack(|| {
        stepped(
            "Split",
            r"RECURSIVE Cnt(_, _)
Cnt(n, acc) == IF n = 0 THEN acc ELSE Cnt(n - 1, (acc * 3 + n) % 101)",
            "Cnt(300 + x, 0) + Cnt(400 - x, 2)",
        )
        .compiles(End::Pass, (7, 7, 7));
    });
}

/// What a deep call gives is inferred from arguments that are soon the same at every level, so
/// that a state has room for it
#[test]
fn what_a_deep_call_gives_has_a_range() {
    on_checker_stack(|| {
        let defs = r"RECURSIVE Cnt(_, _)
Cnt(n, acc) == IF n = 0 THEN acc ELSE Cnt(n - 1, (acc * 3 + n) % 101)
f[n \in 0..90] == IF n = 0 THEN 7 ELSE (f[n - 1] + 64) % 99";
        for (value, most) in [("x + Cnt(70 + x, 0)", 105), ("x + f[80 + x]", 103)] {
            let model = stepped("DeepRange", defs, value).compiles(End::Pass, (7, 7, 7));
            let y = &model.package.plan().schema.vars[1];
            assert_eq!(
                y.bounds,
                Bounds::IntRange {
                    min: 0,
                    max: most,
                    open_low: false,
                    open_high: false
                },
                "{value}"
            );
        }
    });
}

/// A chain of calls is unfolded as deep as any may be where no value bounds it. A run that ends
/// sooner answers, and one that goes past stops
#[test]
fn a_chain_without_a_bound_is_unfolded_and_stops_past_it() {
    on_checker_stack(|| {
        let halves = |most: &str| {
            Case::new(
                "Halves",
                &format!(
                    r"EXTENDS Integers, Sequences
VARIABLES x, s
RECURSIVE Bits(_), Gcd(_, _)
Bits(n) == IF n = 0 THEN <<>> ELSE Append(Bits(n \div 2), n % 2)
Gcd(a, b) == IF b = 0 THEN a ELSE Gcd(b, a % b)
Init == x = 1 /\ s = <<<<>>, 0>>
Next == x < {most} /\ x' = x + 1 /\ s' = <<Bits(x), Gcd(x, 360)>>"
                ),
                CFG,
            )
        };
        halves("500").compiles(End::Pass, (500, 500, 500));
        stepped(
            "Past",
            r"RECURSIVE Up(_, _)
Up(n, k) == IF n >= k THEN 0 ELSE 1 + Up(n + 1, k)",
            "Up(0, IF x < 5 THEN x ELSE 1000)",
        )
        .stops(End::Pass, Some((7, 7, 7)), Some(TrapReason::RecursionDepth));
    });
}

/// Calls that are the last thing their caller does run as a loop, however many a run makes
#[test]
fn tail_calls_without_a_bound_run_as_a_loop() {
    on_checker_stack(|| {
        stepped(
            "Far",
            r"RECURSIVE Up(_, _)
Up(n, k) == IF n >= k THEN n ELSE Up(n + 1, k)",
            "Up(0, IF x < 5 THEN x ELSE 1000)",
        )
        .compiles(End::Pass, (7, 7, 7));
        // one of a LET, that reads what is around it
        stepped(
            "Inner",
            r"G(k) == LET RECURSIVE H(_, _)
            H(n, a) == IF n = 0 THEN a + k ELSE H(n - 1, a + 1)
        IN H(700 + k, 2)",
            "(G(x) + G(1)) % 100",
        )
        .compiles(End::Pass, (7, 7, 7));
        // the state decides where it ends, not the arguments
        stepped(
            "Until",
            r"RECURSIVE Up(_)
Up(n) == IF n >= 300 * x THEN n ELSE Up(n + 1)",
            r"Up(0) \div 300",
        )
        .compiles(End::Pass, (7, 7, 7));
        // Booleans and strings are carried, and a CASE decides
        stepped(
            "Kinds",
            r#"RECURSIVE Walk(_, _, _)
Walk(n, odd, name) ==
  LET m == n - 1 IN
  CASE n = 0 -> <<odd, name>>
    [] n > 0 /\ odd -> Walk(m, FALSE, IF name = "a" THEN "b" ELSE "a")
    [] OTHER -> Walk(m, TRUE, name)"#,
            r#"Walk(300 + 7 * x, x % 2 = 0, "a")"#,
        )
        .compiles(End::Pass, (7, 7, 7));
    });
}

/// A loop carries values with parts, and what TLC makes of them: whether a set lists a member
/// twice, and whether a function is a tuple, one on an interval or a record
#[test]
fn a_loop_carries_sets_and_functions() {
    on_checker_stack(|| {
        stepped(
            "Collects",
            r"RECURSIVE U(_, _)
U(n, s) == IF n <= 0 THEN s ELSE U(n - 1, {v \in s : v < 3 \/ (v + n) % 50 # 0} \cup {n % 5})",
            r"Cardinality(U(300 + x, {7})) % 7",
        )
        .compiles(End::Pass, (7, 7, 7));
        // the argument is a set its calls build, and at first one TLC does not
        for start in ["{x, 7}", "1..x"] {
            stepped(
                "Narrows",
                r"RECURSIVE C(_, _)
C(n, s) == IF n <= 0 THEN s ELSE C(n - 1, s \cap 0..(3 + (n % 3)))",
                &format!("Cardinality(C(150 * x + 3, {start}))"),
            )
            .compiles(End::Pass, (7, 7, 7));
        }
        stepped(
            "Forms",
            r"RECURSIVE Alt(_, _)
Alt(n, f) == IF n <= 0 THEN f = <<1, 2>>
             ELSE Alt(n - 1, IF n % 2 = 0 THEN <<f[1], f[2]>> ELSE [i \in 1..2 |-> f[i]])",
            "IF Alt(300 + x, <<1, 2>>) THEN 1 ELSE 0",
        )
        .compiles(End::Pass, (7, 7, 7));
        stepped(
            "Fields",
            r"RECURSIVE K(_, _)
K(n, r) == IF n <= 0 THEN r ELSE K(n - 1, [r EXCEPT !.a = (@ + r.b) % 9, !.b = (@ + 1) % 5])",
            "K(300 + x, [a |-> 0, b |-> x]).a",
        )
        .compiles(End::Pass, (7, 7, 7));
        // both calls pass the variable on by the name of the argument that holds it
        stepped(
            "PassesOn",
            r"RECURSIVE R(_, _)
R(n, v) == IF n <= 0 THEN v ELSE CASE n > 70 -> R(n - 1, v) [] OTHER -> R(n - 2, v)",
            "R(40 * x + 3, y)",
        )
        .compiles(End::Pass, (7, 7, 7));
        // the test on its length ends its growth
        stepped(
            "Refilled",
            r"RECURSIVE R(_, _)
R(n, s) == IF n <= 0 THEN s ELSE R(n - 1, IF Len(s) > 2 THEN <<>> ELSE Append(s, n % 4))",
            "Len(R(300 * x + 2, <<>>))",
        )
        .compiles(End::Pass, (7, 7, 7));
        // each call writes the record again, so few of them are unfolded before the loop
        stepped(
            "Rebuilt",
            r"RECURSIVE R(_, _, _)
R(n, a, r) == IF n <= 0 THEN r ELSE R(n - (1 + (a % 2)), a % 3, [p |-> r.q, q |-> 1])",
            "R(100 * x, 1, [p |-> 1, q |-> x]).p",
        )
        .compiles(End::Pass, (7, 7, 7));
    });
}

/// The code of unfolded calls grows with the square of them, so a loop runs them from a depth
/// whose code still fits. It is not used where it may stop and they would not: a number that
/// outgrows the range in an argument no call reads, or the forms of all calls' values together
#[test]
fn a_loop_runs_calls_whose_code_would_not_fit() {
    on_checker_stack(|| {
        for (name, body, start) in [
            (
                "Wraps",
                "IF n <= 0 THEN a ELSE K(n - 1, IF a > 20 THEN a - 21 ELSE a + 1)",
                "40 * x + 3, x + 1",
            ),
            (
                "Divides",
                r"IF n <= 0 THEN 10 \div (a + 1) ELSE K(n - 1, IF n > 3 THEN (a + 1) % 9 ELSE 0)",
                "40 * x + 3, x",
            ),
            (
                "Doubles",
                "IF n <= 0 THEN 7 ELSE K(n - 1, a + a)",
                "8 * x + 3, 1",
            ),
            (
                "Together",
                r"IF n <= 0 THEN (IF n > n THEN [v \in 1..2 |-> v % 5] ELSE <<n, 1, 2>>)[2]
           ELSE LET v == [[<<n % 7, n % 5>> EXCEPT ![1] = n % 7] EXCEPT ![3] = (@ + 3) % 5]
                IN IF a \subseteq a THEN v[2] ELSE K(n \div 2, a \cup a)",
                "x, 2..(x % 5)",
            ),
        ] {
            stepped(
                name,
                &format!("RECURSIVE K(_, _)\nK(n, a) == {body}"),
                &format!("K({start})"),
            )
            .compiles(End::Pass, (7, 7, 7));
        }
    });
}

/// An array a recursion updates is the function it starts with, which TLC has built or not, and
/// then the one an EXCEPT gave. Each call finds an integer key in it alike, however many names
/// are between it and the first
#[test]
fn a_recursion_updates_an_array() {
    on_checker_stack(|| {
        let array = |first: &str, start: &str| {
            stepped(
                "Array",
                r"RECURSIVE A(_, _)
A(n, f) == IF n <= 0 THEN f ELSE A(n - 1, [f EXCEPT ![1 + (n % 4)] = (@ + n) % 9])",
                &format!("A({first}, {start})[2]"),
            )
            .compiles(End::Pass, (7, 7, 7));
        };
        array("x + 1", "[i \\in 1..3 |-> x]");
        array("5 * x + 3", "<<x, x, x>>");
        array("5 * x + 3", "[i \\in {1, 2, 3} |-> x]");
        array("150 * x + 3", "[i \\in 1..3 |-> x]");
        array("40 * x + 3", "<<x, x, x>>");
        // `@` is read only where the update has found its key
        for (start, at, key) in [
            ("[i \\in 0..2 |-> x]", "1", "n % 5"),
            (
                "[s \\in {\"a\", \"b\"} |-> x]",
                "\"a\"",
                "IF n % 3 = 0 THEN \"a\" ELSE \"c\"",
            ),
        ] {
            stepped(
                "Keyed",
                &format!(
                    r"RECURSIVE A(_, _)
A(n, f) == IF n <= 0 THEN f ELSE A(n - 1, [f EXCEPT ![{key}] = (@ + n) % 9])"
                ),
                &format!("A(40 * x + 3, {start})[{at}]"),
            )
            .compiles(End::Pass, (7, 7, 7));
        }
        for (start, test) in [("<<x>>", "n > 5"), ("<<x, 1>>", "n > x")] {
            stepped(
                "Shrinks",
                &format!(
                    r"RECURSIVE A(_, _)
A(n, f) == IF n <= 0 THEN f
           ELSE A(n - 1, IF {test} THEN [f EXCEPT ![n % 3] = (@ + 1) % 4] ELSE <<1, 2>>)"
                ),
                &format!("A(40 * x + 3, {start})[1]"),
            )
            .compiles(End::Pass, (7, 7, 7));
        }
    });
}

/// Where an argument may fail, the first calls raise their errors as TLC does, and a loop runs
/// the rest. One that fails in the loop may be one that no call reads, so the run stops
#[test]
fn a_loop_after_the_first_calls_carries_what_may_fail() {
    on_checker_stack(|| {
        let late = |test: &str, step: &str| {
            stepped(
                "Late",
                &format!(
                    r"RECURSIVE K(_, _)
K(n, a) == IF {test} THEN 1 ELSE IF n <= 0 THEN a ELSE K(n - 1, (a + {step}) % 7)"
                ),
                // too many starts to compile each by itself
                "K(100 * x, 0)",
            )
        };
        late("FALSE", r"12 \div (n - 1000)").compiles(End::Pass, (7, 7, 7));
        late(r"10 \div (n - 250) = 77", r"12 \div (n - 1000)").compiles(End::NextError, (4, 4, 4));
        stepped(
            "Unread",
            r"RECURSIVE K(_, _)
K(n, a) == IF n <= 0 THEN 5 ELSE K(n - 1, 12 \div (n - 120))",
            "K(100 * x, 0)",
        )
        .stops(End::Pass, Some((7, 7, 7)), Some(TrapReason::Unsupported));
    });
}

/// The calls of two paths may answer where a loop over all of them compares the forms of their
/// values together
#[test]
fn calls_on_two_paths_keep_their_forms() {
    on_checker_stack(|| {
        stepped(
            "Apart",
            r"RECURSIVE K(_, _, _, _)
K(n, p, q, s) ==
  IF n <= 0 THEN n % 2
  ELSE IF n \in s THEN K(n - 2, [v \in 1..2 |-> n % 2], q, s)
  ELSE IF n \in s THEN K(n - 2, p, \A v \in s : q, 0..(n % 7))
  ELSE K(n - 2, p, n <= n, s)",
            r"K(2 * x, [<<x % 5>> EXCEPT ![x % 4] = 3 % 3, ![x % 2] = (x + x) % 2], x < x, {x % 7})",
        )
        .compiles(End::Pass, (7, 7, 7));
    });
}

/// A body that calls itself on two paths doubles when it is unfolded, and an argument known at
/// compile time that ends none of its calls, or only the last of many, does not change that
#[test]
fn a_loop_runs_calls_on_two_paths() {
    on_checker_stack(|| {
        stepped(
            "Steps",
            r"RECURSIVE Steps(_, _), Two(_, _)
Steps(n, c) == IF n <= 1 THEN c
               ELSE IF n % 2 = 0 THEN Steps(n \div 2, c + 1) ELSE Steps(3 * n + 1, c + 1)
Two(n, a) == IF n = 0 THEN a
             ELSE IF a % 2 = 0 THEN Two(n - 1, a \div 2) ELSE Two(n - 1, 3 * a + 1)",
            "(Steps(x + 1, 0) + Two(40, x + 1)) % 100",
        )
        .compiles(End::Pass, (7, 7, 7));
    });
}

/// An error is raised by the call TLC raises it in, and an argument that fails where no call
/// reads it raises none. The loop evaluates every argument, so it carries no such one
#[test]
fn a_loop_raises_what_its_calls_raise() {
    on_checker_stack(|| {
        stepped(
            "Fails",
            r"RECURSIVE Down(_, _)
Down(n, k) == IF 10 \div (n - k) = 77 THEN 1 ELSE Down(n - 1, k)",
            "IF x < 3 THEN x ELSE Down(x + 500, 1)",
        )
        .compiles(End::NextError, (4, 4, 4));
        stepped(
            "Unread",
            r"RECURSIVE Lazy(_, _)
Lazy(n, a) == IF n = 0 THEN 5 ELSE Lazy(n - 1, 1 \div (n - 1))",
            "Lazy(x % 4, 3)",
        )
        .compiles(End::Pass, (7, 7, 7));
    });
}
