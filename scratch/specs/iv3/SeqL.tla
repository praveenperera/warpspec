---- MODULE SeqL ----
EXTENDS Integers, FiniteSets, Sequences
VARIABLE x
Wide == 1..10000
Init == x = 1
Next == x < 4 /\ x' = x + 1
Inv == Len([y \in Wide |-> y + x]) = 10000
====
