---- MODULE SeqA50000 ----
EXTENDS Integers, FiniteSets, Sequences
VARIABLE x
Wide == 1..50000
Init == x = 1
Next == x < 4 /\ x' = x + 1
Inv == Append([y \in Wide |-> y + x], x)[50001] = x
====
