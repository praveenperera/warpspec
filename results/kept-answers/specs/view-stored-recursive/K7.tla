---- MODULE K7 ----
EXTENDS Naturals, TLC
VARIABLES f, x, y
R[i \in 0..2] == IF i = 0 THEN TRUE \/ (1 \div 0 = 1) ELSE R[i-1]
Init == f = R /\ x = 0 /\ y = 0
Next == f[1] /\ x < 2 /\ x' = x + 1 /\ UNCHANGED <<f, y>>
V == x
====
