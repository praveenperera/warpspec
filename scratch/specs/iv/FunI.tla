---- MODULE FunI ----
EXTENDS Naturals, FiniteSets, Sequences
VARIABLE x
Wide == 1..10000
Big == [a : 1..100, b : 1..100]
Init == x = 1
Next == x < 4 /\ x' = x + 1
f == [y \in Wide |-> y * 2]
Inv == f[x + 9000] = 2 * x + 18000
====
