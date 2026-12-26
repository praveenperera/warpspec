---- MODULE VaryingDomain ----
EXTENDS Naturals
VARIABLE v
Init == v = 0
Next == v = 0 /\ v' = 1
\* mixed entries require the CPU arena; key 2 is absent at v = 1
F == [i \in ((0..v) \cup {}) |-> IF i = 0 THEN 0 ELSE TRUE]
Inv == /\ DOMAIN F = 0..v
       /\ F[0] = 0
       /\ F[2 * v] = 0
====
