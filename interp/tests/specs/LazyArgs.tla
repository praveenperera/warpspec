---- MODULE LazyArgs ----
\* an operator's argument is evaluated only where its body uses it
EXTENDS TLC
VARIABLE x
Init == x = 0 /\ TLCSet(1, 0)
Next == x' = x
Ignore(y) == TRUE
Inv == Ignore(TLCSet(1, 1)) /\ TLCGet(1) = 1
====
