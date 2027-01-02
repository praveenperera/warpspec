---- MODULE K1 ----
EXTENDS Naturals, TLC
VARIABLES f, x
R[i \in 0..2] == IF i = 0 THEN TRUE \/ TRUE ELSE R[i-1]
Init == f = R /\ x = 0
Next == f[1] /\ x < 2 /\ x' = x + 1 /\ f' = f
V == x
====
