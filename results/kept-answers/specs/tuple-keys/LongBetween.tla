---- MODULE LongBetween ----
EXTENDS Integers, Sequences, TLC
VARIABLE x

Init == x = 0
Next == x < 1 /\ x' = x + 1
Inv == x = 1 => (LET F == [i \in {1}, j \in {1} |-> 0] IN F[<<1, 1, 2>>] = 0 /\ F = F /\ F[<<1, 1, 2>>] = 0)
====
