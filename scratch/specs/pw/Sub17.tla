---- MODULE Sub17 ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Inv == {x} \in SUBSET (0..17) /\ (1..x) \in SUBSET (1..40)
====
