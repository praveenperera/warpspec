---- MODULE Drawn ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x \in {E \in SUBSET (1..21) : \A e \in E : e % 7 = 0}
Next == \E y \in x : x' = x \ {y}
Inv == x \subseteq {7, 14, 21} /\ Cardinality(x) <= 3
====
