---- MODULE PairsOfInit ----
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANT P
VARIABLES x, k
Init == x = {<<i, i * 7>> : i \in 1..40} /\ k = 0
Next == k < 3 /\ k' = k + 1 /\ x' = x \cup {<<k, 0 - k>>}
Inv == Cardinality(x) < 50
====
