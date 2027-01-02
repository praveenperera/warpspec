---- MODULE PrintInAppliedEntry ----
\* TLC holds a function argument unbuilt and evaluates the body at each application
EXTENDS Naturals, TLC
VARIABLE x

Twice(f) == f[0] /\ f[0]

Init == x = 0 /\ Twice([i \in 0..1 |-> PrintT(i) /\ x = i])

Next == x < 2 /\ x' = x + 1 /\ Twice([i \in 0..1 |-> PrintT(<<x, i>>)])
====
