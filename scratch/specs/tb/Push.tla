---- MODULE Push ----
EXTENDS Naturals, Integers, Sequences, FiniteSets, TLC
CONSTANT P
VARIABLE x
Init == x = <<>>
Next == \/ Len(x) < 100 /\ x' = x \o [i \in 1..25 |-> (Len(x) + i) % 7]
        \/ Len(x) > 0 /\ x' = SubSeq(x, 1, Len(x) - 10)
Inv == \A i \in 1..Len(x) : x[i] < 7
====
