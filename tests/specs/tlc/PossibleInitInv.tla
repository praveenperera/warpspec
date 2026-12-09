---- MODULE PossibleInitInv ----
\* an initial state that fails the invariant, after TLC evaluated the _POSSIBLE predicates
\* on it
EXTENDS TLC
VARIABLE x
Init == x = 0
Next == UNCHANGED x
One == x = 1
Fails == Assert(x = 1, "witness")
Inv == x = 1
====
