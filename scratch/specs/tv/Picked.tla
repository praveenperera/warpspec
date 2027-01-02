---- MODULE Picked ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Wide == 1..10000
Big == [a : 1..100, b : 1..100]
Pairs == (1..100) \X (1..100)
Even == {2 * i : i \in 1..5000}
S(n) == [i \in 1..n |-> i + x]
Init == x = 1
Next == x < 3 /\ \E y \in Wide : y > 9990 /\ x' = y
Inv == x \in Wide
====
