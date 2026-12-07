---- MODULE SubstOverValue ----
\* a constant the cfg both assigns and replaces takes the replacement, in either order
CONSTANT N
VARIABLE x
Replacement == 1
Init == x = N
Next == x' = x
Inv == x = 0
====
