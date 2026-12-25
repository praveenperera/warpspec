---- MODULE MembershipGuards ----
\* Exercises runtime subset-order, powerset, listed-domain EXCEPT, infinite-set
\* union order, and lazy multi-bound function application.
\* At v = 0, <<0, 1>> sorts before <<1, 2>> and is outside {<<1, TRUE>>}, listed
\* EXCEPT ignores untyped model value M, Nat \cup STRING hits Nat first, and lazy
\* apply at (0, 0) avoids dividing by zero at i = 1.
\* At v = 2, <<2, 1>> is outside {<<1, TRUE>>} without error, but TLC sorts
\* <<1, 2>> before <<2, 1>> and stops evaluating Inv (exit 76) comparing 2 with TRUE.
\* Because the heterogeneous tuple-set ordering depends on TLC's Java receiver dispatch,
\* the GPU target cleanly declines this spec (DeclineReason::IdentitySensitive).
EXTENDS Naturals, Sequences
CONSTANT M
VARIABLE v

FListed == [i \in {1, 2} |-> 2]
FLazy == [i \in {0, 1}, j \in {0} |-> 1 \div (1 - i)]

Init == v = 0
Next == v < 2 /\ v' = v + 2

Inv ==
  /\ ~({<<v, 1>>, <<1, 2>>} \subseteq {<<1, TRUE>>})
  /\ ~({<<v, 1>>, <<1, 2>>} \in SUBSET {<<1, TRUE>>})
  /\ [FListed EXCEPT ![M] = 3] = FListed
  /\ v \in (Nat \cup STRING)
  /\ FLazy[0, 0] = 1
====
