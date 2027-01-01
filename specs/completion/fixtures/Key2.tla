---- MODULE Key2 ----
EXTENDS Naturals
VARIABLE n
G == [k \in {0,1} \X {0,1} |-> k[1] + 1]
Init == n = 0
Next == n' = (n + 1) % 2
Safe == n < 2
====
