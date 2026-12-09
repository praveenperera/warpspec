---- MODULE SubsetWalk ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLE x
Init == x=0
Next == UNCHANGED x
Inv == x=0 /\ (0..2147483647) \subseteq ((Nat \ {5}) \cup Nat)
====
