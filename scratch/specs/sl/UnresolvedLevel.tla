---- MODULE UnresolvedLevel ----
EXTENDS Naturals, Sequences
VARIABLES s, pc
TypeOK == s \in Seq(0..1023) /\ pc \in 0..1
Init == s = [i \in 1..101 |-> 1023] /\ pc = 0
Grow == pc = 0 /\ s' = Append(s, 1023) /\ UNCHANGED pc
Mark == pc = 0 /\ pc' = 1 /\ UNCHANGED s
Next == Grow \/ Mark
Bound == Len(s) <= 101
A == Len(s) <= 101
B == pc = 0
====
