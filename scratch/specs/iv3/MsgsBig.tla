---- MODULE MsgsBig ----
EXTENDS Integers, FiniteSets, Sequences
VARIABLE x
Wide == 1..10000
Big == [a : 1..100, b : 1..100]
Pairs == (1..100) \X (1..100)
Even == {2 * i : i \in 1..5000}
Init == x = {}
Next == Cardinality(x) < 2 /\ \E r \in Big : r.a > 98 /\ r.b > 98 /\ x' = x \cup {r}
Inv == x \subseteq Big /\ Cardinality(Big \ x) = 10000 - Cardinality(x)
====
