---- MODULE CutDiv ----
EXTENDS Naturals, Sequences
VARIABLES s, x
Init == s = [i \in 1..12 |-> 1023] /\ x = 0
TypeOK == s \in Seq(0..1023) /\ x \in 0..10000
Cap == Len(s) <= 12
Inv == x = 0
Next == UNCHANGED s /\ x' = 1 \div (Len(Append(s, 1)) - 13)
====
