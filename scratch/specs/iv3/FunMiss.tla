---- MODULE FunMiss ----
EXTENDS Integers, FiniteSets, Sequences
VARIABLE x
Wide == 1..10000
Init == x = 1
Next == x < 4 /\ x' = x + 1
Inv == LET f == [[y \in 0..5000 |-> y] EXCEPT ![4997 + x] = 7] IN f[4997 + x] = 7
====
