---- MODULE TwoKeyEx ----
EXTENDS Integers, FiniteSets, Sequences
VARIABLE x
Wide == 1..10000
Init == x = 1
Next == x < 4 /\ x' = x + 1
Inv == LET f == [[a \in 0..64, b \in 1..64 |-> a + b * x] EXCEPT ![x, x] = 0] IN f[x, x] = 0 /\ f[64, 64] = 64 + 64 * x
====
