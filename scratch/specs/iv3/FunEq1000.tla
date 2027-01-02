---- MODULE FunEq1000 ----
EXTENDS Integers, FiniteSets, Sequences
VARIABLE x
Wide == 1..1000
Init == x = 1
Next == x < 4 /\ x' = x + 1
Inv == [y \in Wide |-> y * x] = [y \in Wide |-> y * x + 0]
====
