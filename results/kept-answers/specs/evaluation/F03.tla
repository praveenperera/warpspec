---- MODULE F03 ----
EXTENDS Naturals
VARIABLE x
D == {0, 1} \X {0, 1} \X {0, 1}
G == [k \in D |-> k[1] + 1]
K(y) == [G EXCEPT ![<<0, 0, 0>>] = y]
Init == x = 0
Next == x' = (x + 1) % 2
Applied == G[x % 2, 1, 1] = x + 1
====
