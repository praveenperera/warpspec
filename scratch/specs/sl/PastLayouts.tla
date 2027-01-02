---- MODULE PastLayouts ----
EXTENDS Naturals, Sequences
VARIABLES s, pc, w
Wide(n) == [i \in 1..1200 |-> n * 1000000000 + i]
TypeOK == s \in Seq(0..1023) /\ pc \in 0..1
Init == s = [i \in 1..101 |-> 1023] /\ pc = 0 /\ w = Wide(0)
Grow == pc = 0 /\ s' = Append(s, 1023) /\ UNCHANGED pc /\ w' = Wide(1)
Mark == pc = 0 /\ pc' = 1 /\ UNCHANGED s /\ w' = Wide(1)
Next == Grow \/ Mark
Bound == Len(s) <= 101
A == Len(s) <= 101
B == pc = 0
====
