---- MODULE LongRecursiveKept ----
EXTENDS Integers, Sequences, TLC
VARIABLE x
F[i \in {1}, j \in {1}] == IF i = 0 THEN F[i, j] ELSE 0
Init == x = 0
Next == x < 1 /\ x' = x + 1
Inv == x = 1 => (F[<<1, 1, 2>>] = 0)
====
