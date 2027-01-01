---- MODULE Key3 ----
EXTENDS Naturals
VARIABLE n
D == {0,1} \X {0,1} \X {0,1}
G == [k \in D |-> k[1] + 1]
H == IF n = 0 THEN G ELSE [k \in D |-> n]
Init == n = 0
Next == n' = (n + 1) % 2
Safe == G[n % 2,1,1] = n + 1
====
