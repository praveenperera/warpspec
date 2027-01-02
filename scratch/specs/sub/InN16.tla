---- MODULE InN16 ----
EXTENDS Integers, FiniteSets
VARIABLE x
Init == x = {1}
Next == x = {1} /\ x' \in SUBSET (1..16)
Inv == Cardinality(x) >= 0
====
