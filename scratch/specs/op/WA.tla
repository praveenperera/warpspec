---- MODULE WA ----
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANT P
VARIABLE x
Init == x = {}
Next == Cardinality(x) < 300 /\ x' = x \cup {<<Cardinality(x), i>> : i \in 1..40}
Inv == \A y \in x : y[1] < 200
====
