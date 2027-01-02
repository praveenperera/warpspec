---- MODULE s_RegB0 ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLE x
Init == x = 0 /\ (TLCSet(1, 3) \/ TLCSet(1, 4))
Next == UNCHANGED x
====
