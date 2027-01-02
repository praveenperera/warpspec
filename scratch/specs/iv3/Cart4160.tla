---- MODULE Cart4160 ----
EXTENDS Integers, FiniteSets, Sequences
VARIABLE x
Wide == 1..10000
Big == [a : 1..100, b : 1..100]
Pairs == (1..100) \X (1..100)
Even == {2 * i : i \in 1..5000}
Init == x = 1
Next == x < 4 /\ x' = x + 1
Inv == LET f == [p \in (0..64) \X (1..64) |-> p[1] + p[2] * x] IN f[<<64, 64>>] = 64 + 64 * x
====
