---- MODULE InitRec ----
EXTENDS Integers, FiniteSets, Sequences
VARIABLE x
Wide == 1..10000
Big == [a : 1..100, b : 1..100]
Pairs == (1..100) \X (1..100)
Even == {2 * i : i \in 1..5000}
Init == x \in Big
Next == x.a = 100 /\ x' = [x EXCEPT !.a = 1]
Inv == x \in Big
====
