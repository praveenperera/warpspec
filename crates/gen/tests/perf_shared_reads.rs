//! Values a check reads in many places, which the compiled model computes once: reads moved ahead
//! of the condition that guards them, set filters and maps of known members, updates compared by
//! their one changed key, and records of different fields held in one packed form. Each answer is
//! TLC's
#[path = "support/parity.rs"]
mod parity;
use parity::{Case, Counts, End, rustc_agrees};

const CFG: &str = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANT Inv";

/// A module, its text, how its check ends and its counts
type Checked<'a> = (&'a str, &'a str, End, Counts);

/// Compiles each spec, whose searches on the LIR interpreter, Cranelift and rustc give its end
/// and counts
fn agree(specs: &[Checked]) {
    let models: Vec<_> = (specs.iter())
        .map(|(name, body, end, counts)| Case::new(name, body, CFG).compiles(end.clone(), *counts))
        .collect();
    rustc_agrees(&models.iter().collect::<Vec<_>>());
}

#[test]
fn a_guarded_error_is_reached_only_where_its_guard_holds() {
    agree(&[
        (
            "GuardedReads",
            r#"EXTENDS Integers, Sequences
VARIABLES q, x
Init == q = <<>> /\ x = 0
Next == \/ Len(q) < 3 /\ \E i \in 1..3 : q' = Append(q, i) /\ x' = (x + i) % 4
        \/ q # <<>> /\ q' = Tail(q) /\ x' = x
Inv == /\ q # <<>> => Head(q) \in 1..3
       /\ q # <<>> => Head(q) + Len(q) <= 6
       /\ x # 0 => 6 \div x >= 2
       /\ x # 0 => 6 \div x <= 6
       /\ \A i \in 1..Len(q) : i > 1 => q[i - 1] + q[i] > 1"#,
            End::Pass,
            (160, 313, 6),
        ),
        (
            "GuardedFault",
            r#"EXTENDS Integers, Sequences
VARIABLES q, x
Init == q = <<>> /\ x = 1
Next == \/ Len(q) < 3 /\ \E i \in 1..3 : q' = Append(q, i) /\ x' = (x + i) % 4
        \/ q # <<>> /\ q' = Tail(q) /\ x' = x
Inv == /\ q # <<>> => Head(q) \in 1..3
       /\ x > 5 => 6 \div (x - 2) = 1
       /\ q # <<>> => 6 \div x <= 6"#,
            End::InvariantError("Inv".into()),
            (4, 4, 2),
        ),
    ]);
}

#[test]
fn filters_and_maps_of_known_members_keep_their_values_and_errors() {
    agree(&[
        (
            "Images",
            r#"EXTENDS Integers, FiniteSets
VARIABLES s, n
Init == s = {} /\ n = 0
Next == \E i \in 1..5 : /\ s' = (s \cup {i}) \ {n}
                        /\ n' = i
Sq(t) == {(i * i) % 5 : i \in t}
Big(t, k) == {i \in t : i > k}
Inv == /\ Sq(s) \subseteq {0, 1, 4}
       /\ Cardinality(Sq(s)) <= 3
       /\ Big(s, 2) \cup {i \in s : i <= 2} = s
       /\ \A k \in 0..5 : Big(s, k) = s \ (1..k)
       /\ {<<i, i % 2>> : i \in s} = {<<i, IF i \in {2, 4} THEN 0 ELSE 1>> : i \in s}
       /\ {i \in s : i \in {3, 9}} = s \cap {3}"#,
            End::Pass,
            (11, 56, 3),
        ),
        (
            "ImageFault",
            r#"EXTENDS Integers
VARIABLES s
Init == s = {}
Next == \E i \in 1..4 : s' = s \cup {i}
Inv == {10 \div (i - 4) : i \in s} \subseteq -10..10"#,
            End::InvariantError("Inv".into()),
            (5, 5, 2),
        ),
        (
            "ImageViolated",
            r#"EXTENDS Integers
VARIABLES s
Init == s = {}
Next == \E i \in 1..5 : s' = s \cup {i}
Inv == {(i * i) % 7 : i \in s} # {1, 2, 4}"#,
            End::Violated("Inv".into()),
            (17, 34, 4),
        ),
        (
            "Memo",
            r#"EXTENDS Integers, FiniteSets
VARIABLES s, m
Init == s = {} /\ m = 0
Next == \E i \in 1..4 : s' = s \cup {i} /\ m' = i
Over(t, k) == Cardinality({i \in t : i > k})
Fits(t, u) == Cardinality({i \in t : i \in u})
Inv == /\ \A k \in 0..3 : Over(s, k) >= Over(s, k + 1)
       /\ \A k \in 0..4 : Over(s, m) <= Over(s, 0)
       /\ Fits(s, {1, 2}) + Fits(s, {3, 4}) = Cardinality(s)
       /\ Fits(s, {m}) <= 1
       /\ \A u \in SUBSET {1, 4} : Fits(s, u) <= Cardinality(u)"#,
            End::Pass,
            (33, 133, 5),
        ),
    ]);
}

#[test]
fn updates_equal_their_base_only_where_the_new_value_does() {
    agree(&[
        (
            "Updates",
            r#"EXTENDS Integers
VARIABLES f, same, k
Init == f = [i \in 1..3 |-> 0] /\ same = TRUE /\ k = 0
Next == \E i \in 1..4, v \in 0..1 :
          LET g == [f EXCEPT ![i] = v] IN
          /\ f' = g
          /\ same' = (g = f)
          /\ k' = IF [g EXCEPT ![1] = 1] = [f EXCEPT ![1] = 1] THEN i ELSE 0
Inv == k = 4 => same"#,
            End::Pass,
            (49, 393, 5),
        ),
        (
            "RecordUpdates",
            r#"EXTENDS Integers
VARIABLES r, d
Init == r = [a |-> 0, b |-> {}, c |-> <<0>>] /\ d = {}
Next == \E v \in 0..2 :
          \/ LET t == [r EXCEPT !.a = v] IN r' = t /\ d' = IF t = r THEN {"none"} ELSE {"a"}
          \/ LET t == [r EXCEPT !.b = @ \cup {v}] IN r' = t /\ d' = IF t = r THEN {"none"} ELSE {"b"}
          \/ LET t == [r EXCEPT !.c = <<v>>, !.a = @] IN r' = t /\ d' = IF t # r THEN {"c"} ELSE {}
Inv == "c" \in d => r.c # <<3>>"#,
            End::Pass,
            (351, 3160, 7),
        ),
        (
            "Clauses",
            r#"EXTENDS Naturals
VARIABLES r
Init == r = [f |-> [i \in 1..2 |-> 0], g |-> [i \in 1..2 |-> 0]]
Next == \E i \in 1..2, v \in 0..2 :
          \/ r' = [r EXCEPT !.f = [k \in 1..2 |-> v], !.f[i] = @ + 1, !.g[i] = v]
          \/ r' = [r EXCEPT !.g[i] = r.f[i], !.f = [@ EXCEPT ![i] = 0]]
          \/ r' = [r EXCEPT !.f[i] = 0, !.g = r.f, !.g[i] = @ + 0]
Inv == \A i \in 1..2 : r.f[i] \in 0..3 /\ r.g[i] \in 0..3"#,
            End::Pass,
            (78, 1405, 6),
        ),
    ]);
}

#[test]
fn powersets_are_equal_where_their_bases_are() {
    agree(&[(
        "Powers",
        r#"EXTENDS Integers, FiniteSets
VARIABLES s, t, e
Init == s = {} /\ t = {} /\ e = TRUE
Next == \E i \in 1..3 : \/ s' = s \cup {i} /\ t' = t /\ e' = (SUBSET s' = SUBSET t)
                        \/ t' = t \cup {i} /\ s' = s /\ e' = (SUBSET s = SUBSET t')
Inv == /\ e <=> s = t
       /\ (SUBSET s \subseteq SUBSET t) <=> s \subseteq t
       /\ (SUBSET (s \cup {1}) = {{}, {1}}) <=> s \subseteq {1}"#,
        End::Pass,
        (64, 385, 7),
    )]);
}

#[test]
fn records_of_different_fields_share_a_packed_queue_and_set() {
    agree(&[
        (
            "MessageQueues",
            r#"EXTENDS Naturals, Sequences, FiniteSets
VARIABLES q, log, bal
Msgs == [type : {"a"}, bal : 0..1] \cup [type : {"b"}, bal : 0..1, val : {"x", "y"}] \cup {[type |-> "c"]}
Init == q = <<>> /\ log = {} /\ bal = 0
Next == \/ Len(q) < 2 /\ \E m \in Msgs : q' = Append(q, m) /\ UNCHANGED <<log, bal>>
        \/ /\ q # <<>> /\ q' = Tail(q)
           /\ LET m == Head(q) IN
              /\ bal' = IF m.type = "c" THEN bal ELSE m.bal
              /\ log' = IF m.type = "b" THEN log \cup {m} ELSE IF m.type = "c" THEN {} ELSE log
Inv == /\ \A i \in 1..Len(q) : q[i] \in Msgs /\ (q[i].type = "b" => q[i].val \in {"x", "y"})
       /\ \A m \in log : m \in Msgs /\ m.type = "b"
       /\ Cardinality({m \in Msgs : m \in log}) = Cardinality(log)"#,
            End::Pass,
            (1824, 3585, 11),
        ),
        (
            "Misplaced",
            r#"EXTENDS Naturals, Sequences
VARIABLES m, log, was
Msgs == [t : {"a"}, n : 0..1] \cup [t : {"b"}, n : 0..1, v : {"x", "y"}] \cup {[t |-> "c"]}
Init == m = [t |-> "c"] /\ log = {} /\ was = FALSE
Next == \E k \in Msgs : /\ m' = k
                        /\ log' = IF m.t = "b" THEN log \cup {m} ELSE log \ {m}
                        /\ was' = (m \in log)
Inv == /\ was => log # {}
       /\ \A k \in log : k.t = "b"
       /\ (m \in log) = (\E k \in log : k = m)
       /\ (m \in {k \in Msgs : k.t = "a"}) = (m.t = "a")"#,
            End::Pass,
            (217, 1520, 7),
        ),
    ]);
}

#[test]
fn a_field_holds_whichever_record_a_step_builds() {
    Case::new(
        "QueuedBoth",
        r#"EXTENDS Naturals, Sequences
VARIABLES x, q
Init == x = 0 /\ q = <<[a |-> 0]>>
Next == /\ x < 2
        /\ q' = Append(q, [b |-> IF x = 0 THEN [c |-> 1] ELSE [d |-> 1]])
        /\ \E i \in 1..(3 + x), j \in 1..3 : x' = x + 1
Inv == x = 2 => q[2].b = [c |-> 1] /\ q[3].b = [d |-> 1]"#,
        CFG,
    )
    .compiles(End::Pass, (3, 22, 3));
    agree(&[
        (
            "QueuedOnce",
            r#"EXTENDS Naturals, Sequences
VARIABLES x, q
Init == x = 0 /\ q = <<[a |-> 0]>>
Next == /\ x = 0
        /\ q' = Append(q, [b |-> IF x = 0 THEN [c |-> 1] ELSE [d |-> 1]])
        /\ \E i \in 1..(3 + x), j \in 1..3 : x' = 1
Inv == x = 1 => q[2].b = [c |-> 1]"#,
            End::Pass,
            (2, 10, 2),
        ),
        (
            "Narrowed",
            r#"EXTENDS Naturals
VARIABLES x, r
Init == x = 0 /\ r = [c |-> 1]
Next == x = 0 /\ x' = 1 /\ r' = IF x = 0 THEN [c |-> 2] ELSE [d |-> 1]
Inv == r.c = x + 1"#,
            End::Pass,
            (2, 2, 2),
        ),
    ]);
}

#[test]
fn every_action_of_a_split_walk_is_reached() {
    agree(&[(
        "ManyActions",
        r#"EXTENDS Naturals
VARIABLES at, seen
Init == at = 0 /\ seen = {}
A0 == at = 0 /\ at' = 1 /\ \E j \in 0..1 : seen' = {j, 0}
A1 == at = 1 /\ at' = 2 /\ \E j \in 0..1 : seen' = {j, 1}
A2 == at = 2 /\ at' = 3 /\ \E j \in 0..1 : seen' = {j, 2}
A3 == at = 3 /\ at' = 4 /\ \E j \in 0..1 : seen' = {j, 0}
A4 == at = 4 /\ at' = 5 /\ \E j \in 0..1 : seen' = {j, 1}
A5 == at = 5 /\ at' = 6 /\ \E j \in 0..1 : seen' = {j, 2}
A6 == at = 6 /\ at' = 7 /\ \E j \in 0..1 : seen' = {j, 0}
A7 == at = 7 /\ at' = 8 /\ \E j \in 0..1 : seen' = {j, 1}
A8 == at = 8 /\ at' = 9 /\ \E j \in 0..1 : seen' = {j, 2}
A9 == at = 9 /\ at' = 10 /\ \E j \in 0..1 : seen' = {j, 0}
A10 == at = 10 /\ at' = 11 /\ \E j \in 0..1 : seen' = {j, 1}
A11 == at = 11 /\ at' = 12 /\ \E j \in 0..1 : seen' = {j, 2}
A12 == at = 12 /\ at' = 13 /\ \E j \in 0..1 : seen' = {j, 0}
A13 == at = 13 /\ at' = 14 /\ \E j \in 0..1 : seen' = {j, 1}
A14 == at = 14 /\ at' = 15 /\ \E j \in 0..1 : seen' = {j, 2}
A15 == at = 15 /\ at' = 16 /\ \E j \in 0..1 : seen' = {j, 0}
A16 == at = 16 /\ at' = 17 /\ \E j \in 0..1 : seen' = {j, 1}
A17 == at = 17 /\ at' = 18 /\ \E j \in 0..1 : seen' = {j, 2}
A18 == at = 18 /\ at' = 19 /\ \E j \in 0..1 : seen' = {j, 0}
A19 == at = 19 /\ at' = 20 /\ \E j \in 0..1 : seen' = {j, 1}
A20 == at = 20 /\ at' = 21 /\ \E j \in 0..1 : seen' = {j, 2}
A21 == at = 21 /\ at' = 22 /\ \E j \in 0..1 : seen' = {j, 0}
A22 == at = 22 /\ at' = 23 /\ \E j \in 0..1 : seen' = {j, 1}
A23 == at = 23 /\ at' = 24 /\ \E j \in 0..1 : seen' = {j, 2}
A24 == at = 24 /\ at' = 25 /\ \E j \in 0..1 : seen' = {j, 0}
A25 == at = 25 /\ at' = 26 /\ \E j \in 0..1 : seen' = {j, 1}
A26 == at = 26 /\ at' = 27 /\ \E j \in 0..1 : seen' = {j, 2}
A27 == at = 27 /\ at' = 28 /\ \E j \in 0..1 : seen' = {j, 0}
A28 == at = 28 /\ at' = 29 /\ \E j \in 0..1 : seen' = {j, 1}
A29 == at = 29 /\ at' = 30 /\ \E j \in 0..1 : seen' = {j, 2}
A30 == at = 30 /\ at' = 31 /\ \E j \in 0..1 : seen' = {j, 0}
A31 == at = 31 /\ at' = 32 /\ \E j \in 0..1 : seen' = {j, 1}
A32 == at = 32 /\ at' = 33 /\ \E j \in 0..1 : seen' = {j, 2}
A33 == at = 33 /\ at' = 34 /\ \E j \in 0..1 : seen' = {j, 0}
A34 == at = 34 /\ at' = 35 /\ \E j \in 0..1 : seen' = {j, 1}
A35 == at = 35 /\ at' = 36 /\ \E j \in 0..1 : seen' = {j, 2}
A36 == at = 36 /\ at' = 37 /\ \E j \in 0..1 : seen' = {j, 0}
A37 == at = 37 /\ at' = 38 /\ \E j \in 0..1 : seen' = {j, 1}
A38 == at = 38 /\ at' = 39 /\ \E j \in 0..1 : seen' = {j, 2}
A39 == at = 39 /\ at' = 40 /\ \E j \in 0..1 : seen' = {j, 0}
Next == A0 \/ A1 \/ A2 \/ A3 \/ A4 \/ A5 \/ A6 \/ A7 \/ A8 \/ A9 \/ A10 \/ A11 \/ A12 \/ A13 \/ A14 \/ A15 \/ A16 \/ A17 \/ A18 \/ A19 \/ A20 \/ A21 \/ A22 \/ A23 \/ A24 \/ A25 \/ A26 \/ A27 \/ A28 \/ A29 \/ A30 \/ A31 \/ A32 \/ A33 \/ A34 \/ A35 \/ A36 \/ A37 \/ A38 \/ A39
Inv == at < 38"#,
        End::Violated("Inv".into()),
        (76, 148, 39),
    )]);
}
