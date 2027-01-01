---- MODULE Live2 ----
EXTENDS Naturals
VARIABLE n
D == {0,1} \X {0,1} \X {0,1}
F == [k \in D |-> k[1] + n]
Init == n = 0
Next == n' = (n + 1) % 2
Safe == (IF n = 0 THEN F ELSE [k \in D |-> n + k[1]])[<<n, 0, 1>>] = n + n
====
