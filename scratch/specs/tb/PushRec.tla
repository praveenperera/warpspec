---- MODULE PushRec ----
EXTENDS Naturals, Integers, Sequences, FiniteSets, TLC
CONSTANT P
VARIABLE x
Init == x = <<>>
Next == \/ Len(x) < 80 /\ x' = x \o [i \in 1..20 |-> [v |-> i % 4, s |-> IF i % 2 = 0 THEN "e" ELSE "o"]]
        \/ Len(x) > 0 /\ x' = SubSeq(x, 8, Len(x))
Inv == \A i \in 1..Len(x) : x[i].v \in 0..3
====
