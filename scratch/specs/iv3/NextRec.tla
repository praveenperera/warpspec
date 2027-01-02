---- MODULE NextRec ----
EXTENDS Integers, FiniteSets, Sequences
VARIABLE x
Wide == 1..10000
Big == [a : 1..100, b : 1..100]
Pairs == (1..100) \X (1..100)
Even == {2 * i : i \in 1..5000}
Init == x = [a |-> 1, b |-> 1]
Next == x.a < 3 /\ \E r \in Big : r.a = x.a + 1 /\ r.b > 97 /\ x' = r
Inv == x \in Big
====
