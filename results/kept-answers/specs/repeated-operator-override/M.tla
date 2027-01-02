---- MODULE M ----
EXTENDS Naturals, TLC
VARIABLE x
K(n) == n
Other(n) == K(n) + 1
Ten(n) == n + 10
INSTANCE Z
Init == x = 0 /\ PrintT(<<K(0), Other(0)>>)
Next == x' = x
Inv == Other(0) = 11
====
