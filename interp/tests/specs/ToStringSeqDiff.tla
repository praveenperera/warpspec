---- MODULE ToStringSeqDiff ----
EXTENDS Integers, Sequences, TLC
VARIABLE x

Init == x = 0
Next == UNCHANGED x
Inv == x = 0 /\ ToString(Seq(Nat \ {0})) # ""
====
