---- MODULE InfiniteDiff ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == x = 0 /\ (~IsFiniteSet(Nat \ Nat))
====
