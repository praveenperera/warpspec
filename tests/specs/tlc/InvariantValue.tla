---- MODULE InvariantValue ----
\* The cfg gives the invariant a value, so it is no action
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == x' = x
Param(i) == x = i
State == x = 0
====
