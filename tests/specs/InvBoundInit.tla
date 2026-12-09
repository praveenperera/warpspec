---- MODULE InvBoundInit ----
\* An initial state past an invariant bound, which TLC reports before it writes any state
EXTENDS Naturals
VARIABLE x
Init == x \in {0, 5}
Next == x' = x
Inv == x < 2
====
