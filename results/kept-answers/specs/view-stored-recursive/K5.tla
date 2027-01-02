---- MODULE K5 ----
EXTENDS Naturals, TLC
VARIABLES x, f
Init == x = 0 /\ f = LET g[i \in 0..3] == IF i = 0 THEN TRUE ELSE (g[i-1] \/ g[i-1]) IN g
Next == /\ f[2] /\ x < 2 /\ x' \in {x + 1}
        /\ f' = f
V == x
====
