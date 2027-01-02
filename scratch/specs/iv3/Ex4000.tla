---- MODULE Ex4000 ----
EXTENDS Integers, FiniteSets, Sequences
VARIABLE x
Wide == 1..10000
Big == [a : 1..100, b : 1..100]
Pairs == (1..100) \X (1..100)
Even == {2 * i : i \in 1..4000}
Init == x = 1
Next == x < 4 /\ x' = x + 1
Inv == LET f == [[y \in 0..4000 |-> y] EXCEPT ![3995 + x] = 7] IN f[3995 + x] = 7 /\ f[2000 + x] = 2000 + x
====
