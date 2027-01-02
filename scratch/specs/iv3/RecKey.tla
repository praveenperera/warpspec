---- MODULE RecKey ----
EXTENDS Integers, FiniteSets, Sequences
VARIABLE x
Wide == 1..10000
Init == x = 1
Next == x < 4 /\ x' = x + 1
Inv == LET f == [r \in [a : 0..64, b : 1..64] |-> r.a + r.b * x] IN f[[a |-> x, b |-> 64]] = x + 64 * x
====
