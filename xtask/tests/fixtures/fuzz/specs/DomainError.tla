---- MODULE DomainError ----
\* f[x] is outside f's domain at x = 2, an evaluation error TLC reports with exit
\* status 75
EXTENDS Integers
VARIABLE x
f == [i \in 0..1 |-> i]
Init == x = 0
Next == x < 3 /\ f[x] >= 0 /\ x' = x + 1
Spec == Init /\ [][Next]_x
Inv == TRUE
====
