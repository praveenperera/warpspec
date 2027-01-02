---- MODULE P ----
EXTENDS Naturals, TLC
VARIABLE x
K(n) == n
Other(n) == K(n) + 1
Ten(n) == n + 10
INSTANCE Z
Init == x = 0
Next == x' = x /\ PrintT(<<K(x), Other(x)>>)
====
