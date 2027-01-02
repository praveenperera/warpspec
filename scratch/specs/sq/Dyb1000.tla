---- MODULE Dyb1000 ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = <<>>
Next == Len(x) < 1000 /\ x' = [i \in 1..(Len(x)*2+1) |-> i]
Inv == Len(x \o x) = 2 * Len(x) /\ Len(SubSeq(x, 2, Len(x))) <= Len(x) /\ Len(SelectSeq(x, LAMBDA e: e > 3)) <= Len(x)
====
