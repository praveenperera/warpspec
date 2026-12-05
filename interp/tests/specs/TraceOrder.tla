---- MODULE TraceOrder ----
EXTENDS Integers
VARIABLE x

Init == x = 0
A(k) == x = 0 /\ x' = k
Next == A(1) \/ A(2) \/ UNCHANGED x
Inv == x < 2
====
