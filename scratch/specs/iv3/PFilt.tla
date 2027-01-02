---- MODULE PFilt ----
EXTENDS Integers, FiniteSets, Sequences
VARIABLE x
Wide == 1..10000
Big == [a : 1..100, b : 1..100]
Pairs == (1..100) \X (1..100)
Even == {2 * i : i \in 1..5000}
Init == x = 1
Next == x < 4 /\ x' = x + 1
Inv == Cardinality({p \in Pairs : p[1] + p[2] = 100 + x}) = 101 - x
====
