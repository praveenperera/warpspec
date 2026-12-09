---- MODULE StringProductBound ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == Len(ToString((1..4) \X (1..4))) > 0
====
