---- MODULE F01 ----
EXTENDS TLC, F01Z
D == {0, 1} \X {0, 1} \X {0, 1}
G == [k \in D |-> k[1] + 1]
H == IF x = 0 THEN G ELSE [k \in D |-> x]
P == x = 0 /\ PrintT("p")
Next == x' = (x + 1) % 2
Applied == G[x % 2, 1, 1] = x + 1
====
