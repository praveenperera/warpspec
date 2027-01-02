---- MODULE s_K6x3 ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLES x

Init == x = 0
Next == x = 0 /\ x' = 1
Inv == x = 0 \/ (SUBSET {1} \in {SUBSET {"a"}})
====
