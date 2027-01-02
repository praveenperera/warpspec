---- MODULE InitFilt ----
EXTENDS Integers, FiniteSets, Sequences
VARIABLE x
Wide == 1..10000
Big == [a : 1..100, b : 1..100]
Pairs == (1..100) \X (1..100)
Even == {2 * i : i \in 1..5000}
Init == x \in {y \in Wide : y % 7 = 0}
Next == x < 15 /\ x' = x + 1
Inv == x \in Wide
====
