---- MODULE Ex1000 ----
EXTENDS Integers, FiniteSets, Sequences
VARIABLE x
Wide == 1..10000
Big == [a : 1..100, b : 1..100]
Pairs == (1..100) \X (1..100)
Even == {2 * i : i \in 1..1000}
Init == x = 1
Next == x < 4 /\ x' = x + 1
Inv == LET f == [[y \in 0..1000 |-> y] EXCEPT ![995 + x] = 7] IN f[995 + x] = 7 /\ f[500 + x] = 500 + x
====
