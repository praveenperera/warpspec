//! Checks whose sets, recursion and guards the pipeline settles before the search runs, against
//! the reference interpreter on every engine
//!
//! The counts are TLC's, from `tla2tools.jar` with one worker

#[path = "support/parity.rs"]
mod parity;

use parity::{Case, Decline, End, violated};

fn case(name: &str, body: &str, checks: &str) -> Case {
    Case::new(
        name,
        body,
        &format!("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n{checks}\n"),
    )
}

/// A recursive definition whose arguments the state decides is unrolled for each argument the
/// search can pass it, whether it gives a number, a set's fold or a function's entry
#[test]
fn recursion_is_followed_once_for_each_known_argument() {
    case(
        "RecNumber",
        r"EXTENDS Integers
VARIABLES x, y
RECURSIVE F(_)
F(n) == IF n = 0 THEN 1 ELSE n * F(n - 1)
Init == x = 0 /\ y = 0
Next == x < 5 /\ x' = x + 1 /\ y' = F(x)",
        "",
    )
    .compiles(End::Pass, (6, 6, 6));
    case(
        "RecSequence",
        r"EXTENDS Integers, Sequences
VARIABLES q, y
RECURSIVE Sum(_)
Sum(s) == IF s = <<>> THEN 0 ELSE Head(s) + Sum(Tail(s))
Init == q = <<>> /\ y = 0
Next == \/ Len(q) < 3 /\ \E i \in 1..2 : q' = Append(q, i) /\ y' = y
        \/ y' = Sum(q) /\ q' = q",
        "",
    )
    .compiles(End::Pass, (49, 84, 5));
    case(
        "RecSet",
        r"EXTENDS Integers
VARIABLES q, y
RECURSIVE Sum(_)
Sum(s) == IF s = {} THEN 0 ELSE LET e == CHOOSE z \in s : TRUE IN e + Sum(s \ {e})
Init == q = {} /\ y = 0
Next == \/ \E i \in 1..4 : q' = q \cup {i} /\ y' = y
        \/ y' = Sum(q) /\ q' = q",
        "",
    )
    .compiles(End::Pass, (74, 371, 6));
    case(
        "RecFunction",
        r"EXTENDS Integers
VARIABLES s, m
Maximum(S) ==
  LET Max[T \in SUBSET S] ==
        IF T = {} THEN -1
        ELSE LET n == CHOOSE n \in T : TRUE
                 rmax == Max[T \ {n}]
             IN  IF n >= rmax THEN n ELSE rmax
  IN  Max[S]
Init == s = {} /\ m = 0
Next == \E i \in 0..2 : s' = s \cup {i} /\ m' = Maximum(s)",
        "",
    )
    .compiles(End::Pass, (15, 46, 4));
    case(
        "RecBits",
        r"EXTENDS Integers
VARIABLES s, w
RECURSIVE And(_, _, _, _)
And(a, b, n, m) == LET exp == 2^n
                   IN IF m = 0 THEN 0
                      ELSE exp * ((a \div exp) % 2) * ((b \div exp) % 2) + And(a, b, n + 1, m \div 2)
a & b == And(a, b, 0, a)
Init == s = 5 /\ w = 0
Next == \E d \in {1, 2, 4} : s' = (s + d) % 8 /\ w' = (s & d)",
        "",
    )
    .compiles(End::Pass, (19, 58, 5));
    case(
        "RecBitsInSet",
        r"EXTENDS Integers
VARIABLES s, w
RECURSIVE And(_, _, _, _)
And(a, b, n, m) == LET exp == 2^n
                   IN IF m = 0 THEN 0
                      ELSE exp * ((a \div exp) % 2) * ((b \div exp) % 2) + And(a, b, n + 1, m \div 2)
a & b == And(a, b, 0, a)
Pow(i) == i & (i - 1) = 0
S(n) == {i \in 1..(2^n - 1) : Pow(i)}
Init == s = 5 /\ w = 0
Next == \E d \in S(3) : s' = (s + d) % 8 /\ w' = (s & (d - 1))",
        "",
    )
    .compiles(End::Pass, (16, 49, 4));
}

/// TLC walks a definition used as an action's conjunct as an action, so each disjunct that holds
/// gives a successor, and an error it raises stops the step where it stands
#[test]
fn a_guard_over_known_arguments_keeps_each_way_it_holds() {
    case(
        "GuardForks",
        r"EXTENDS Integers
VARIABLES s, w
RECURSIVE And(_, _, _, _)
And(a, b, n, m) == LET exp == 2^n
                   IN IF m = 0 THEN 0
                      ELSE exp * ((a \div exp) % 2) * ((b \div exp) % 2) + And(a, b, n + 1, m \div 2)
a & b == And(a, b, 0, a)
Fork(x, d) == \/ x & d = d
              \/ x & 1 = 1
              \/ x = 0
Init == s = 0 /\ w = 0
Next == \E d \in {1, 2, 4} : Fork(s, d) /\ s' = (s + d) % 8 /\ w' = (s & d)",
        "",
    )
    .compiles(End::Pass, (19, 59, 5));
    case(
        "GuardBranches",
        r"EXTENDS Integers
VARIABLES s, w
RECURSIVE And(_, _, _, _)
And(a, b, n, m) == LET exp == 2^n
                   IN IF m = 0 THEN 0
                      ELSE exp * ((a \div exp) % 2) * ((b \div exp) % 2) + And(a, b, n + 1, m \div 2)
a & b == And(a, b, 0, a)
G(x) == IF x & 2 = 2 THEN x > 2 \/ x > 1 ELSE \E i \in 1..x : i > 3
Init == s = 3 /\ w = 0
Next == \/ (G(s) /\ s' = (s + 1) % 8 /\ w' = (w + 1) % 3)
        \/ (~G(s) /\ s' = (s + 3) % 8 /\ w' = w)",
        "",
    )
    .compiles(End::Pass, (18, 31, 18));
    case(
        "GuardFails",
        r"EXTENDS Integers
VARIABLES s, w
RECURSIVE And(_, _, _, _)
And(a, b, n, m) == LET exp == 2^n
                   IN IF m = 0 THEN 0
                      ELSE exp * ((a \div exp) % 2) * ((b \div exp) % 2) + And(a, b, n + 1, m \div 2)
a & b == And(a, b, 0, a)
G(x) == /\ 7 \div (x & 6) > 0
        /\ TRUE \/ x > 3
Init == s = 3 /\ w = 0
Next == G(s) /\ s' = (s + 1) % 8 /\ w' = 0",
        "",
    )
    .compiles(End::NextError, (6, 10, 6));
    case(
        "ValueFails",
        r"EXTENDS Integers
VARIABLES s, w
RECURSIVE And(_, _, _, _)
And(a, b, n, m) == LET exp == 2^n
                   IN IF m = 0 THEN 0
                      ELSE exp * ((a \div exp) % 2) * ((b \div exp) % 2) + And(a, b, n + 1, m \div 2)
a & b == And(a, b, 0, a)
Bad(x) == 7 \div (x & 6)
Init == s = 3 /\ w = 0
Next == s' = (s + 1) % 8 /\ w' = Bad(s)",
        "",
    )
    .compiles(End::NextError, (6, 6, 6));
    case(
        "GuardBeforeAssignment",
        r"EXTENDS Integers
VARIABLES b, x
RECURSIVE AllPos(_)
AllPos(S) == S = {} \/ (LET e == CHOOSE y \in S : TRUE IN e > 0 /\ AllPos(S \ {e}))
Init == b = TRUE /\ x = 0
Next == x < 2 /\ AllPos(IF b THEN {1} ELSE {2}) /\ x' = x + 1 /\ b' = b",
        "",
    )
    .compiles(End::NextError, (2, 2, 2));
    case(
        "GuardPastAssignment",
        r"EXTENDS Integers
VARIABLES b, x
RECURSIVE AllPos(_)
AllPos(S) == S = {} \/ (LET e == CHOOSE y \in S : TRUE IN e > 0 /\ AllPos(S \ {e}))
Init == b \in BOOLEAN /\ x = 0
Next == x < 2 /\ x' = x + 1 /\ b' = b /\ AllPos(IF b THEN {1} ELSE {2})",
        "",
    )
    .compiles(End::Pass, (6, 6, 3));
}

/// A set the analysis knows only by its size and what its members may be is still quantified over,
/// filtered, mapped and chosen from, each possible member present or not
#[test]
fn a_set_known_by_its_size_is_read_member_by_member() {
    case(
        "SizedExists",
        r"EXTENDS Integers, FiniteSets
VARIABLES s, m
U == [k : 0..1, a : 1..6]
Init == s = {} /\ m = 0
Few == Cardinality(s) <= 2
Add == \E u \in U : s' = s \cup {u} /\ UNCHANGED m
Next == Add \/ (m' = (IF \E r \in s : r.a = 3 /\ r.k = 1 THEN 1 ELSE 0) /\ UNCHANGED s)",
        "CONSTRAINT Few",
    )
    .compiles(End::Pass, (91, 1184, 4));
    case(
        "SizedForall",
        r"EXTENDS Integers, FiniteSets
VARIABLES s, m
U == [k : 0..1, a : 1..6]
Init == s = {} /\ m = 0
Few == Cardinality(s) <= 2
Add == \E u \in U : s' = s \cup {u} /\ UNCHANGED m
Next == Add \/ (m' = (IF \A r \in s : r.a > 2 \/ r.k = 1 THEN 1 ELSE 0) /\ UNCHANGED s)",
        "CONSTRAINT Few",
    )
    .compiles(End::Pass, (158, 2055, 4));
    case(
        "SizedFirst",
        r"EXTENDS Integers, FiniteSets
VARIABLES s, m
U == [k : 0..1, a : 1..6]
Init == s = {} /\ m = 0
Few == Cardinality(s) <= 2
Add == \E u \in U : s' = s \cup {u} /\ UNCHANGED m
Next == Add \/ (s # {} /\ m' = (CHOOSE r \in s : TRUE).a /\ UNCHANGED s)",
        "CONSTRAINT Few",
    )
    .compiles(End::Pass, (217, 2821, 4));
    case(
        "SizedChoose",
        r"EXTENDS Integers, FiniteSets
VARIABLES s, m
U == [k : 0..1, a : 1..6]
Init == s = {} /\ m = 0
Few == Cardinality(s) <= 2
Add == \E u \in U : s' = s \cup {u} /\ UNCHANGED m
Next == Add \/ ((\E r \in s : r.k = 1) /\ m' = (CHOOSE r \in s : r.k = 1).a /\ UNCHANGED s)",
        "CONSTRAINT Few",
    )
    .compiles(End::Pass, (151, 1987, 4));
    case(
        "SizedChooseNone",
        r"EXTENDS Integers, FiniteSets
VARIABLES s, m
U == [k : 0..1, a : 1..6]
Init == s = {} /\ m = 0
Few == Cardinality(s) <= 2
Add == \E u \in U : s' = s \cup {u} /\ UNCHANGED m
Next == Add \/ (m' = (CHOOSE r \in s : r.k = 1).a /\ UNCHANGED s)",
        "CONSTRAINT Few",
    )
    .compiles(End::NextError, (13, 13, 2));
    case(
        "SizedFilter",
        r"EXTENDS Integers, FiniteSets
VARIABLES s, m
U == [k : 0..1, a : 1..6]
Init == s = {} /\ m = 0
Few == Cardinality(s) <= 2
Add == \E u \in U : s' = s \cup {u} /\ UNCHANGED m
Next == Add \/ (m' = Cardinality({r \in s : r.k = 1}) /\ UNCHANGED s)",
        "CONSTRAINT Few",
    )
    .compiles(End::Pass, (151, 1964, 4));
    case(
        "SizedMap",
        r"EXTENDS Integers, FiniteSets
VARIABLES s, m
U == [k : 0..1, a : 1..6]
Init == s = {} /\ m = 0
Few == Cardinality(s) <= 2
Add == \E u \in U : s' = s \cup {u} /\ UNCHANGED m
Next == Add \/ (m' = Cardinality({r.a : r \in s}) /\ UNCHANGED s)",
        "CONSTRAINT Few",
    )
    .compiles(End::Pass, (217, 2822, 4));
    case(
        "SizedRemove",
        r"EXTENDS Integers, FiniteSets
VARIABLES s, m
U == [k : 0..1, a : 1..6]
Init == s = {} /\ m = 0
Few == Cardinality(s) <= 2
Add == \E u \in U : s' = s \cup {u} /\ UNCHANGED m
Next == Add \/ (\E r \in s : r.k = 0 /\ m' = r.a /\ s' = s \ {r})",
        "CONSTRAINT Few",
    )
    .compiles(End::Pass, (553, 7141, 5));
    case(
        "SizedPairs",
        r"EXTENDS Integers, FiniteSets
VARIABLES s, m
U == [k : 0..1, a : 1..6]
Init == s = {} /\ m = 0
Few == Cardinality(s) <= 2
Add == \E u \in U : s' = s \cup {u} /\ UNCHANGED m
Next == Add \/ (\E r, q \in s : r.a = q.a + 1 /\ m' = r.a /\ s' = s \ {r, q})",
        "CONSTRAINT Few",
    )
    .compiles(End::Pass, (474, 5809, 6));
    case(
        "SizedInvariant",
        r"EXTENDS Integers, FiniteSets
VARIABLES s, m
U == [k : 0..1, a : 1..6]
Init == s = {} /\ m = 0
Few == Cardinality(s) <= 2
Add == \E u \in U : s' = s \cup {u} /\ UNCHANGED m
Inv == \A r, q \in s : r.a = q.a => r.k <= 1
Next == Add \/ (m' = (IF \A r \in s : r.a \in 1..2 THEN Cardinality(s) ELSE 0) /\ UNCHANGED s)",
        "CONSTRAINT Few\nINVARIANT Inv",
    )
    .compiles(End::Pass, (127, 1652, 4));
}

/// Messages of different fields share one set. A message of one shape joins the set, a filter
/// keeps the ones its predicate can hold of, and a field only some have is read only where the
/// type field tells them apart
#[test]
fn sets_hold_records_of_several_shapes() {
    case(
        "MixedSend",
        r#"EXTENDS Integers, FiniteSets
VARIABLES ms, a
Send(m) == ms' = ms \cup {m}
Init == ms = {} /\ a = 0
Ask == \E i \in 1..2 : Send([type |-> "req", id |-> i]) /\ UNCHANGED a
Answer == \E i \in 1..2 : Send([type |-> "ack", id |-> i, v |-> a]) /\ a' = (a + 1) % 2
Next == Ask \/ Answer"#,
        "",
    )
    .compiles(End::Pass, (84, 337, 8));
    case(
        "MixedReply",
        r#"EXTENDS Integers, FiniteSets
VARIABLES ms, a
Send(m) == ms' = ms \cup {m}
Init == ms = {} /\ a = 0
Ask == \E i \in 1..2 : Send([type |-> "req", id |-> i]) /\ UNCHANGED a
Answer == \E m \in ms : m.type = "req" /\ Send([type |-> "ack", id |-> m.id, v |-> a]) /\ a' = (a + 1) % 2
Next == Ask \/ Answer"#,
        "",
    )
    .compiles(End::Pass, (30, 111, 8));
    case(
        "MixedThree",
        r#"EXTENDS Integers, FiniteSets
VARIABLES ms, a
Send(m) == ms' = ms \cup {m}
Init == ms = {} /\ a = 0
Ask == \E i \in 1..2 : Send([type |-> "req", id |-> i]) /\ UNCHANGED a
Answer == \E m \in ms : m.type = "req" /\ Send([type |-> "ack", id |-> m.id, v |-> a]) /\ a' = (a + 1) % 2
Done == [type |-> "ack", id |-> 1, v |-> 1] \in ms /\ Send([type |-> "done"]) /\ UNCHANGED a
Next == Ask \/ Answer \/ Done"#,
        "",
    )
    .compiles(End::Pass, (44, 193, 9));
    case(
        "MixedFirst",
        r#"EXTENDS Integers, FiniteSets
VARIABLES ms, a
Send(m) == ms' = ms \cup {m}
Init == ms = {} /\ a = 0
Ask == \E i \in 1..2 : Send([type |-> "req", id |-> i]) /\ UNCHANGED a
Answer == \E m \in ms : m.type = "req" /\ Send([type |-> "ack", id |-> m.id, v |-> a]) /\ a' = (a + 1) % 2
Read == LET s == {m \in ms : m.type = "ack" /\ m.id = 1}
        IN  s # {} /\ a' = (CHOOSE m \in s : TRUE).v /\ UNCHANGED ms
Next == Ask \/ Answer \/ Read
Inv == \A m \in ms : m.type = "ack" => m.v \in 0..1"#,
        "INVARIANT Inv",
    )
    .compiles(End::Pass, (34, 150, 8));
    case(
        "MixedChoose",
        r#"EXTENDS Integers, FiniteSets
VARIABLES ms, a
Send(m) == ms' = ms \cup {m}
Init == ms = {} /\ a = 0
Ask == \E i \in 1..2 : Send([type |-> "req", id |-> i]) /\ UNCHANGED a
Answer == \E m \in ms : m.type = "req" /\ Send([type |-> "ack", id |-> m.id, v |-> a]) /\ a' = (a + 1) % 2
Read == LET s == {m \in ms : m.type = "ack" /\ m.id = 1}
        IN  /\ \E m \in s : m.v >= a
            /\ a' = (CHOOSE m \in s : m.v >= a).v
            /\ UNCHANGED ms
Next == Ask \/ Answer \/ Read"#,
        "",
    )
    .compiles(End::Pass, (30, 132, 8));
    case(
        "MixedMaximum",
        r#"EXTENDS Integers, FiniteSets
VARIABLES ms, a
Send(m) == ms' = ms \cup {m}
Init == ms = {} /\ a = 0
Ask == \E i \in 1..2 : Send([type |-> "req", id |-> i]) /\ UNCHANGED a
Answer == \E m \in ms : m.type = "req" /\ Send([type |-> "ack", id |-> m.id, v |-> a]) /\ a' = (a + 1) % 2
Maximum(S) ==
  LET Max[T \in SUBSET S] ==
        IF T = {} THEN -1
        ELSE LET n == CHOOSE n \in T : TRUE
                 rmax == Max[T \ {n}]
             IN  IF n >= rmax THEN n ELSE rmax
  IN  Max[S]
Read == LET s == {m \in ms : m.type = "ack" /\ m.id = 1}
            top == Maximum({m.v : m \in s})
        IN  s # {} /\ a' = (CHOOSE m \in s : m.v = top).v /\ UNCHANGED ms
Next == Ask \/ Answer \/ Read"#,
        "",
    )
    .compiles(End::Pass, (34, 150, 8));
    case(
        "MixedTyped",
        r#"EXTENDS Integers, FiniteSets
VARIABLES ms, a
Send(m) == ms' = ms \cup {m}
Init == ms = {} /\ a = 0
Ask == \E i \in 1..2 : Send([type |-> "req", id |-> i]) /\ UNCHANGED a
Answer == \E m \in ms : m.type = "req" /\ Send([type |-> "ack", id |-> m.id, v |-> a]) /\ a' = (a + 1) % 2
Next == Ask \/ Answer
Message == [type : {"req"}, id : 1..2] \cup [type : {"ack"}, id : 1..2, v : 0..1]
Inv == ms \subseteq Message /\ ms \in SUBSET Message"#,
        "INVARIANT Inv",
    )
    .compiles(End::Pass, (30, 111, 8));
}

/// `(+)`, `(-)`, `BagIn` and `CopiesIn`, which TLC runs in Java on any function
#[test]
fn bag_operators_follow_tlcs_java() {
    case(
        "BagAddTake",
        r#"EXTENDS Naturals, Bags
VARIABLE b
Init == b = SetToBag({"p", "q"}) (+) SetToBag({"p"})
Next == \E k \in {"p", "q"} : BagIn(k, b) /\ b' = b (-) SetToBag({k})"#,
        "",
    )
    .compiles(End::Pass, (6, 8, 4));
    case(
        "BagCopies",
        r"EXTENDS Naturals, Bags
VARIABLES b, n
Init == b = EmptyBag /\ n = 0
Next == n < 3 /\ \E k \in 1..2 : b' = b (+) SetToBag({k}) /\ n' = n + 1
Inv == CopiesIn(1, b) + CopiesIn(2, b) = n",
        "INVARIANT Inv",
    )
    .compiles(End::Pass, (10, 13, 4));
    case(
        "BagDropsNonPositive",
        r"EXTENDS Integers, Bags, TLC
VARIABLE x
Init == x = 0
Next == x = 0 /\ x' = 1 /\ (<<0, -1, 3>> (-) <<5>>) = (3 :> 3)",
        "",
    )
    .compiles(End::Pass, (2, 2, 2));
    case(
        "BagAddCount",
        r"EXTENDS Integers, Bags, TLC
VARIABLE x
Init == x = 0
Next == x' = 1 /\ (<<1>> (+) <<x>>) = <<1>>",
        "",
    )
    .compiles(End::NextError, (1, 1, 1));
    case(
        "BagAddSet",
        r"EXTENDS Integers, Bags, TLC
VARIABLE x
Init == x = 0
Next == x' = 1 /\ (<<1>> (+) {1}) = <<1>>",
        "",
    )
    .compiles(End::NextError, (1, 1, 1));
    case(
        "BagAddFirst",
        r#"EXTENDS Integers, Bags, TLC
VARIABLE x
Init == x = 0
Next == x' = 1 /\ (<<"a">> (+) <<1>>) = <<1>>"#,
        "",
    )
    .compiles(End::NextError, (1, 1, 1));
    case(
        "BagTakeSet",
        r"EXTENDS Integers, Bags, TLC
VARIABLE x
Init == x = 0
Next == x' = 1 /\ (<<1>> (-) {1}) = <<1>>",
        "",
    )
    .compiles(End::NextError, (1, 1, 1));
    case(
        "BagInSet",
        r"EXTENDS Integers, Bags, TLC
VARIABLE x
Init == x = 0
Next == x' = 1 /\ BagIn(1, {1})",
        "",
    )
    .compiles(End::NextError, (1, 1, 1));
    case(
        "BagInText",
        r#"EXTENDS Integers, Bags, TLC
VARIABLE x
Init == x = 0
Next == x' = 1 /\ BagIn(1, <<"a">>)"#,
        "",
    )
    .compiles(End::NextError, (1, 1, 1));
    case(
        "BagCopiesSet",
        r"EXTENDS Integers, Bags, TLC
VARIABLE x
Init == x = 0
Next == x' = 1 /\ CopiesIn(1, {1}) = 1",
        "",
    )
    .compiles(End::NextError, (1, 1, 1));
}

/// A bag computed on integers is stored as the sequence it is where only sequences go, and
/// compares with one as the function on its positions
#[test]
fn a_bag_on_positions_is_kept_as_a_sequence() {
    case(
        "BagTwice",
        r"EXTENDS Naturals, Bags
VARIABLES b, n
Init == b = SetToBag({1}) /\ n = 0
Next == n < 2 /\ n' = n + 1 /\ b' = b (+) SetToBag({2})
Inv == (b (+) b) # b",
        "INVARIANT Inv",
    )
    .compiles(End::Pass, (3, 3, 3));
    case(
        "BagWider",
        r"EXTENDS Naturals, Sequences, Bags
VARIABLES b, n
Init == b = SetToBag({1, 2}) /\ n = 0
Next == n < 3 /\ n' = n + 1 /\ b' = [i \in DOMAIN b \cup {n + 1} |-> i + n]
Inv == b # <<9>>",
        "INVARIANT Inv",
    )
    .compiles(End::Pass, (4, 4, 4));
    case(
        "BagInFunction",
        r#"EXTENDS Naturals, Sequences, Bags
VARIABLES b, n
Init == b = [p \in {"a", "b"} |-> SetToBag({1})] /\ n = 0
Next == n < 2 /\ n' = n + 1 /\ \E p \in {"a", "b"} : b' = [b EXCEPT ![p] = @ (+) SetToBag({2})]
Inv == Len(b["a"]) < 3"#,
        "INVARIANT Inv",
    )
    .compiles(End::Pass, (6, 7, 3));
    case(
        "BagInRecord",
        r"EXTENDS Naturals, Bags
VARIABLES b, n
Init == b = [x |-> SetToBag({1}), y |-> 4] /\ n = 0
Next == n < 2 /\ n' = n + 1 /\ b' = [x |-> b.x (+) b.x, y |-> n]
Inv == b.x # <<4>>",
        "INVARIANT Inv",
    )
    .compiles(violated("Inv"), (3, 3, 3));
}

/// TLC evaluates a definition of no parameter that reads no state once, to a Boolean, so its
/// disjuncts never fork a state, unlike the same disjunction written in the action
#[test]
fn only_a_disjunction_tlc_walks_gives_two_successors() {
    case(
        "ConstantGuardInit",
        r"EXTENDS Naturals
VARIABLE x
Write == TRUE \/ TRUE
Init == Write /\ x = 0
Next == UNCHANGED x",
        "",
    )
    .compiles(End::Pass, (1, 2, 1));
    case(
        "ConstantGuardNext",
        r"EXTENDS Naturals
VARIABLE x
Write == TRUE \/ TRUE
Init == x = 0
Next == Write /\ x' = 0",
        "",
    )
    .compiles(End::Pass, (1, 2, 1));
    case(
        "ConstantGuardPassed",
        r"EXTENDS Naturals
VARIABLE x
Write == TRUE \/ TRUE
Op(P(_)) == P(1)
W(a) == Write
Init == x = 0
Next == Op(W) /\ x' = 0",
        "",
    )
    .compiles(End::Pass, (1, 2, 1));
    case(
        "WrittenGuard",
        r"EXTENDS Naturals
VARIABLE x
Write == TRUE \/ TRUE
Init == (TRUE \/ TRUE) /\ x = 0
Next == LET W == Write IN W /\ x' = 0",
        "",
    )
    .compiles(End::Pass, (1, 3, 1));
}

/// A module an `INSTANCE` instantiates reads its own definitions, and what the instance
/// substitutes, as written, where the root reads the values TLC computed at startup
#[test]
fn an_instance_walks_its_definitions_as_written() {
    let instance = |name: &str, root: &str| {
        let root = format!("EXTENDS Naturals\nVARIABLE x\nInit == x = 0\n{root}");
        let module = r"CONSTANT C
VARIABLE y
Z == TRUE \/ TRUE
F == [i \in {1} |-> Z]
R == [a |-> F]
Own == Z /\ y' = y
Entry == F[1] /\ y' = y
Nested == R.a[1] /\ y' = y
Substituted == C /\ y' = y";
        Case::with_modules(
            name,
            &[(name, &root), ("Reads", module)],
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        )
    };
    let written = r"I == INSTANCE Reads WITH C <- TRUE \/ TRUE, y <- x";
    for (name, next, generated) in [
        ("ReadsOwn", "I!Own", 3),
        ("ReadsEntry", "I!Entry", 3),
        ("ReadsSubstituted", "I!Substituted", 3),
        ("ReadsCopy", r"I!Z /\ x' = x", 2),
        ("ReadsCopyEntry", r"I!F[1] /\ x' = x", 2),
    ] {
        instance(name, &format!("{written}\nNext == {next}"))
            .compiles(End::Pass, (1, generated, 1));
    }
    instance(
        "ReadsDefinition",
        "W == TRUE \\/ TRUE\nI == INSTANCE Reads WITH C <- W, y <- x\nNext == I!Substituted",
    )
    .compiles(End::Pass, (1, 2, 1));
    // a function another value holds may be unbuilt still, so its entry is walked or tested
    instance("ReadsNested", &format!("{written}\nNext == I!Nested")).declines(
        End::Pass,
        (1, 3, 1),
        Decline::Identity,
    );
}

/// An existential over a few known sets or strings is written out a value at a time, in TLC's
/// order: strings by the order it met them
#[test]
fn a_choice_among_known_values_is_one_case_each() {
    case(
        "ChoiceOfSets",
        r"VARIABLE x
Init == x = {}
Next == \E m \in SUBSET {1, 2, 3} : x' = m
Inv == x # {1, 2} /\ x # {3}",
        "INVARIANT Inv",
    )
    .compiles(violated("Inv"), (4, 5, 2));
    case(
        "ChoiceOfStrings",
        r#"VARIABLE x
Init == x = ""
Next == \E m \in {"zzz_first", "aaa_second"} : x' = m
Inv == x = """#,
        "INVARIANT Inv",
    )
    .compiles(violated("Inv"), (2, 2, 2));
}

/// A successor is written part by part over the state it leaves, so one that swaps, moves or
/// rotates parts still reads each as it was
#[test]
fn updates_read_every_part_before_they_write_one() {
    case(
        "PartsOfQueues",
        r#"EXTENDS Naturals, Sequences, FiniteSets, TLC
VARIABLES q, n
P == {"p1","p2","p3"}
Init == q = [p \in P |-> <<>>] /\ n = 0
Send(p,r) == Len(q[r]) < 3 /\ q' = [q EXCEPT ![r] = Append(@, [k |-> "m", c |-> n])] /\ n' = (n + 1) % 3
Move(p,r) == p # r /\ q[p] # <<>> /\ Len(q[r]) < 3 /\ q' = [q EXCEPT ![p] = Tail(@), ![r] = Append(@, Head(q[p]))] /\ UNCHANGED n
Swap(p,r) == p # r /\ Len(q[p]) > 1 /\ q' = [q EXCEPT ![p] = q[r], ![r] = q[p]] /\ UNCHANGED n
Ack(p) == q[p] # <<>> /\ Head(q[p]).c = 2 /\ q' = [q EXCEPT ![p] = Append(Tail(@), [k |-> "ack", c |-> 0])] /\ UNCHANGED n
Next == \E p, r \in P : Send(p,r) \/ Move(p,r) \/ Swap(p,r) \/ Ack(p)
C == Len(q["p1"]) + Len(q["p2"]) + Len(q["p3"]) < 4
Inv == \A p \in P : \A i \in 1..Len(q[p]) : q[p][i].c \in 0..2
T == \A p \in P : q[p] # <<[k |-> "m", c |-> 2], [k |-> "ack", c |-> 0], [k |-> "m", c |-> 1]>>"#,
        "CONSTRAINT C\nINVARIANTS Inv T",
    )
    .compiles(End::Pass, (136, 1927, 7));
    case(
        "PartsOfSequences",
        r"EXTENDS Naturals, Sequences, FiniteSets, TLC
VARIABLES a, b
Init == a = <<>> /\ b = <<>>
Next == \/ \E x \in 0..2 : Len(a) < 6 /\ a' = Append(a, x) /\ b' = b
        \/ a # <<>> /\ b' = a /\ a' = Tail(a)
        \/ b # <<>> /\ a' = Append(b, Len(a) % 3) /\ b' = <<>>
        \/ a # <<>> /\ b' = Append(b, Head(a)) /\ a' = b
C == Len(a) + Len(b) < 5",
        "CONSTRAINT C",
    )
    .compiles(End::Pass, (301, 1678, 6));
    case(
        "PartsOfSets",
        r#"EXTENDS Naturals, Sequences, FiniteSets, TLC
VARIABLES s, t
U == {"x","y","z"}
Init == s = {} /\ t = [u \in U |-> {}]
Next == \/ \E u \in U : s' = s \cup {u} /\ UNCHANGED t
        \/ \E u \in s : s' = s \ {u} /\ t' = [t EXCEPT ![u] = {u} \cup @]
        \/ \E u \in U : t' = [t EXCEPT ![u] = s, !["x"] = @ \cap {"y","z"}] /\ s' = U \ s
        \/ \E u, v \in s : u # v /\ s' = t[u] \cup t[v] /\ t' = [t EXCEPT ![u] = {}]
        \/ s = {"x","z"} /\ s' = {} /\ t' = [t EXCEPT !["y"] = t["x"]]
        \/ "z" \in t["x"] /\ s # U /\ s' = t["y"] \cup s /\ UNCHANGED t
        \/ s # {} /\ t["y"] = {} /\ s' = s \cap t["z"] /\ UNCHANGED t
Inv == /\ s \in SUBSET U /\ Cardinality(s) <= 3
       /\ {x \in s : x \in t[x]} \subseteq U
Small == Cardinality(t["x"]) + Cardinality(t["y"]) + Cardinality(t["z"]) < 4"#,
        "CONSTRAINT Small\nINVARIANT Inv",
    )
    .compiles(End::Pass, (980, 9629, 10));
}

/// SYMMETRY moves each key's domain bit and count to its image's
#[test]
fn a_bag_keyed_by_symmetric_values_keeps_its_counts() {
    case(
        "SymmetricBag",
        r"EXTENDS Integers, Bags, TLC
CONSTANT P
VARIABLE net
Init == net \in {SetToBag({p}) : p \in P}
Send(p) == /\ CopiesIn(p, net) < 2
           /\ net' = net (+) SetToBag({p})
Recv(p) == /\ BagToSet(net) /= {p}
           /\ net' = net (-) SetToBag({p})
Next == \/ \E p \in P : Send(p)
        \/ \E p \in BagToSet(net) : Recv(p)
Inv == /\ BagToSet(net) /= {}
       /\ \A p \in DOMAIN net : net[p] \in 1..2
Perms == Permutations(P)",
        "CONSTANT P = {p1, p2, p3}\nSYMMETRY Perms\nINVARIANT Inv",
    )
    .compiles(End::Pass, (9, 38, 6));
    case(
        "PlainBag",
        r"EXTENDS Integers, Bags, TLC
CONSTANT P
VARIABLE net
Init == net \in {SetToBag({p}) : p \in P}
Send(p) == /\ CopiesIn(p, net) < 2
           /\ net' = net (+) SetToBag({p})
Recv(p) == /\ BagToSet(net) /= {p}
           /\ net' = net (-) SetToBag({p})
Next == \/ \E p \in P : Send(p)
        \/ \E p \in BagToSet(net) : Recv(p)
Inv == /\ BagToSet(net) /= {}
       /\ \A p \in DOMAIN net : net[p] \in 1..2
Perms == Permutations(P)",
        "CONSTANT P = {p1, p2, p3}\nINVARIANT Inv",
    )
    .compiles(End::Pass, (26, 102, 6));
}
