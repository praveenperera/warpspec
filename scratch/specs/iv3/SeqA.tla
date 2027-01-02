---- MODULE SeqA ----
EXTENDS Integers, FiniteSets, Sequences
VARIABLE x
Wide == 1..10000
Init == x = 1
Next == x < 4 /\ x' = x + 1
Inv == Append([y \in Wide |-> y + x], x)[10001] = x
====
