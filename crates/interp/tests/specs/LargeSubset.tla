---- MODULE LargeSubset ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLE x
Init == x=0
Next == UNCHANGED x
Inv == x=0 /\ (1..1000001) \subseteq Nat
====
