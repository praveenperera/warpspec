---- MODULE s_Hj1 ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLES x
A(f) == \E h \in {[S \in SUBSET {1} |-> f]} : h[{1}][{1}]
Init == x = 0
Next == x < 2 /\ A([S \in SUBSET {1} |-> TRUE \/ TRUE]) /\ x' = x + 1
====
