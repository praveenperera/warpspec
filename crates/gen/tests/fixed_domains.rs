//! A long function on a fixed domain compiles its body once

#[path = "support/parity.rs"]
mod parity;

use parity::{Case, End, on_checker_stack};

const CFG: &str = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";

fn case(name: &str, defs: &str) -> Case {
    Case::new(
        name,
        &format!("EXTENDS Integers, Sequences, TLC\nVARIABLE n\n{defs}"),
        CFG,
    )
}

/// The node budget has no room for a copy of the body at each key
#[test]
fn the_body_is_compiled_once_for_all_keys() {
    on_checker_stack(|| {
        // enough terms for 400 copies to outgrow the node budget
        let body: Vec<String> = (1..=40)
            .map(|t| format!("(((i + {t}) * k) % {})", t + 2))
            .collect();
        let body = body.join(" + ");
        for (name, keys) in [("Keys", "1..400"), ("Named", "Dom")] {
            case(
                name,
                &format!(
                    r"Dom == 1..400
F(k) == [i \in {keys} |-> {body}]
Init == n = 0
Next == n < 3 /\ n' = n + 1 /\ F(n) # F(n + 1)"
                ),
            )
            .compiles(End::Pass, (4, 4, 4));
        }
    });
}

/// What reads the function finds the length and every entry it has
#[test]
fn the_entries_are_read_as_they_are_written_out() {
    on_checker_stack(|| {
        case(
            "Reads",
            r"F(k) == [i \in 1..100 |-> i + k]
Init == n = 0
Next ==
  /\ n < 4
  /\ LET f == F(n) IN
     /\ Len(f) = 100 /\ DOMAIN f = 1..100
     /\ f # Tail(f) /\ Head(f) = n + 1 /\ f[100 - n] = 100
     /\ f = [i \in 1..100 |-> n + i]
  /\ n' = n + 1",
        )
        .compiles(End::Pass, (5, 5, 5));
        case(
            "Updated",
            r"F(k) == [i \in 1..100 |-> (i + k) % 3]
Init == n = 0
Next ==
  /\ n < 4
  /\ LET f == [F(n) EXCEPT ![n + 97] = @ + 7] IN
     /\ f # F(n) /\ f[n + 97] = F(n)[n + 97] + 7 /\ f[n + 96] = F(n)[n + 96]
     /\ [f EXCEPT ![n + 98] = 9] # f
  /\ n' = n + 1",
        )
        .compiles(End::Pass, (4, 4, 4));
        case(
            "Records",
            r"F(k) == [i \in 1..100 |-> [a |-> (i + k) % 3, b |-> i = k, c |-> <<i, {k, 1}>>]]
Init == n = 0
Next ==
  /\ n < 4
  /\ F(n)[n + 1].a = (2 * n + 1) % 3 /\ F(n) # F(n + 1)
  /\ (n > 0 => F(n)[n].b) /\ F(n)[100].c = <<100, {n, 1}>>
  /\ n' = n + 1",
        )
        .compiles(End::Pass, (5, 5, 5));
    });
}

/// A function no form stores is no part of a state; one a state holds is stored as before
#[test]
fn a_stored_function_keeps_its_entries() {
    on_checker_stack(|| {
        Case::new(
            "Stored",
            r"EXTENDS Integers
VARIABLES n, f
F(k) == [i \in 1..60 |-> (i + k) % 3]
Init == n = 0 /\ f = F(0)
Next == n < 5 /\ \E j \in 1..3 : f[j] = 1 /\ n' = n + j /\ f' = [F(n + 1) EXCEPT ![n + j] = 2]",
            CFG,
        )
        .compiles(End::Pass, (4, 4, 4));
    });
}

/// The first key whose entry fails is the error, and the entries before it are evaluated
#[test]
fn an_entry_that_fails_stops_the_others() {
    on_checker_stack(|| {
        case(
            "FailsAtOne",
            r"F(k) == [i \in 1..100 |-> 10 \div (i + k - 60)]
Init == n = 0
Next == n < 5 /\ n' = IF n = 2 THEN Len(Append(F(n), 1)) ELSE n + 1",
        )
        .compiles(End::NextError, (3, 3, 3));
        // it does not fail for the keys it has
        case(
            "FailsAtNone",
            r"F(k) == [i \in 1..100 |-> 10 \div (i + k)]
Init == n = 0
Next == n < 5 /\ n' = n + 1 /\ F(n) # <<>>",
        )
        .compiles(End::Pass, (6, 6, 6));
    });
}

/// Entries of several kinds, and entries known when the model is compiled, are written out
#[test]
fn entries_of_no_common_form_are_written_out() {
    on_checker_stack(|| {
        case(
            "Kinds",
            r"F(k) == [i \in 1..70 |-> IF i % 2 = 0 THEN k ELSE <<k>>]
Init == n = 0
Next == n < 4 /\ n' = n + 1 /\ F(n)[2] = n /\ F(n)[3] = <<n>> /\ F(n) # F(n + 1)",
        )
        .compiles(End::Pass, (5, 5, 5));
        case(
            "Known",
            r"F(k) == [i \in 1..300 |-> IF i = 7 THEN k ELSE i * i]
Init == n = 0
Next == n < 4 /\ n' = n + 1 /\ F(n)[7] = n /\ F(n)[300] = 90000 /\ F(n) # F(n + 1)",
        )
        .compiles(End::Pass, (5, 5, 5));
    });
}

/// A body of `n` terms over the key `i`, its place `at` among the keys and the number `k`
fn terms(n: usize, at: &str) -> String {
    let terms: Vec<String> = (1..=n)
        .map(|t| format!("((({at} + {t}) * k) % {})", t % 90 + 2))
        .collect();
    terms.join(" + ")
}

/// The keys may be any integers or the model values of a constant set. A program that outgrows
/// the compiler with the body written out at each of fewer keys runs it in a loop too
#[test]
fn a_heavy_body_is_compiled_once_for_keys_of_any_kind() {
    on_checker_stack(|| {
        let heavy = |at: &str| terms(700, at);
        case(
            "Shifted",
            &format!(
                r"F(k) == [i \in (-9)..40 |-> {}]
Init == n = 0
Next == n < 3 /\ n' = n + 1 /\ LET f == F(n) IN
  f # [i \in (-9)..40 |-> i] /\ DOMAIN f = (-9)..40 /\ (f[n - 9] = 0 <=> n = 0)",
                heavy("(i + 10)")
            ),
        )
        .compiles(End::Pass, (4, 4, 4));
        case(
            "Scattered",
            &format!(
                r"Dom == {{i * i : i \in 0..49}}
F(k) == [i \in Dom |-> {}]
Init == n = 0
Next == n < 3 /\ n' = n + 1
  /\ LET g == F(n)
         f == [g EXCEPT ![(n + 2) * (n + 2)] = @ + 5] IN
     /\ f # g /\ f[(n + 2) * (n + 2)] = g[(n + 2) * (n + 2)] + 5
     /\ f[(n + 3) * (n + 3)] = g[(n + 3) * (n + 3)]",
                heavy("i")
            ),
        )
        .compiles(End::Pass, (4, 4, 4));
        // the third step's function fails at 36
        Case::new(
            "ScatteredFails",
            &format!(
                r"EXTENDS Integers
VARIABLES n, f
Dom == {{i * i : i \in 0..49}}
F(k) == [i \in Dom |-> (10 \div (IF k = 3 /\ i \in {{36, 49}} THEN i - 36 ELSE 1)) + {}]
Init == n = 0 /\ f = [i \in Dom |-> 0]
Next == n < 5 /\ n' = n + 1 /\ f' = F(n + 1)",
                heavy("i")
            ),
            CFG,
        )
        .compiles(End::NextError, (3, 3, 3));
        let names: Vec<String> = (1..=40).map(|i| format!("m{i:02}")).collect();
        let of = names.join(", ");
        Case::new(
            "ModelValues",
            &format!(
                r"EXTENDS Integers
CONSTANTS M, m07
VARIABLES n, m
F(k) == [i \in M |-> IF i = m07 THEN 0 ELSE {}]
Init == n = 0 /\ m \in {{m07, CHOOSE x \in M : x # m07}}
Next == n < 3 /\ n' = n + 1 /\ m' = m /\ (F(n + 1)[m] = 0 <=> m = m07)",
                heavy("(IF i = m THEN 1 ELSE 2)")
            ),
            &format!("CONSTANTS M = {{{of}}}\nm07 = m07\n{CFG}"),
        )
        .compiles(End::Pass, (8, 8, 4));
    });
}

/// A state stores the function the loop made
#[test]
fn a_heavy_stored_function_keeps_its_entries() {
    on_checker_stack(|| {
        Case::new(
            "StoredShifted",
            &format!(
                r"EXTENDS Integers
VARIABLES n, f
F(k) == [i \in 0..40 |-> [a |-> ({}) % 5, b |-> i >= k]]
Init == n = 0 /\ f = [i \in 0..40 |-> [a |-> i % 5, b |-> TRUE]]
Next == n < 5 /\ \E j \in 1..3 :
  f[j].b /\ n' = n + j /\ f' = [F(n + 1) EXCEPT ![n + j].a = 4]",
                terms(1000, "i")
            ),
            CFG,
        )
        .compiles(End::Pass, (15, 21, 4));
    });
}

/// A key of a long sequence is compared with its length, and no set of its positions is built
#[test]
fn a_long_sequence_is_read_at_any_key() {
    on_checker_stack(|| {
        let tail = |name: &str, next: &str| {
            case(
                name,
                &format!(
                    "F(k) == [i \\in 1..90 |-> i + k]\nInit == n = 0\nNext == n < 4 /\\ n' = n + 1 /\\ {next}"
                ),
            )
        };
        tail("TailKnownKey", "Tail(F(n))[2] = n + 3").compiles(End::Pass, (5, 5, 5));
        tail("TailRunKey", "Tail(F(n))[n + 86] = 2 * n + 87").compiles(End::Pass, (5, 5, 5));
        tail("TailPastEnd", "Tail(F(n))[n + 87] = 2 * n + 88").compiles(End::NextError, (4, 4, 4));
        tail("TailBeforeFirst", "Tail(F(n))[2 - n] = 3").compiles(End::NextError, (3, 3, 3));
        Case::new(
            "OtherLongSequence",
            r"EXTENDS Integers, Sequences
VARIABLES n, q
D == 1..90
F(k) == [i \in D |-> ((((3 + k) % 4) - Len(<<k, i>>)) % 4)]
G(k) == [i \in 1..90 |-> SelectSeq(q, LAMBDA z : z > 0)]
Init == n = 0 /\ q = <<>>
Next == n < 4 /\ n' = n + 1 /\ q' = <<n>>
  /\ (\E a \in D : F(n)[a] = F(n)[1] /\ a > 2) /\ G(n) = G(n)",
            CFG,
        )
        .compiles(End::Pass, (5, 5, 5));
    });
}

/// A loop keeps less of each entry than a copy of the body for each key. Where a later use
/// needs more, the entries are written out
#[test]
fn a_use_the_loop_does_not_serve_has_its_entries_written_out() {
    on_checker_stack(|| {
        for (name, value) in [
            (
                "SelectedDomain",
                r"Cardinality(DOMAIN SelectSeq(F(n), LAMBDA z : z % 2 = 0))",
            ),
            (
                "SelectedMember",
                r"Cardinality({j \in DOMAIN SelectSeq(F(n), LAMBDA z : z > 60) : j > 1})",
            ),
            ("PartDomain", "Cardinality(DOMAIN SubSeq(F(n), 2, 60 + n))"),
        ] {
            Case::new(
                name,
                &format!(
                    "EXTENDS Integers, Sequences, FiniteSets\nVARIABLES n, y\n\
                     F(k) == [i \\in 1..66 |-> i + k]\nInit == n = 0 /\\ y = 0\n\
                     Next == n < 4 /\\ n' = n + 1 /\\ y' = {value}"
                ),
                CFG,
            )
            .compiles(End::Pass, (5, 5, 5));
        }
    });
}
