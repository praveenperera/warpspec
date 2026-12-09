---- MODULE RealSet ----
\* TLC cannot decide membership in Real
EXTENDS Reals
VARIABLE x
Init == x = 0
Next == x' = x
Inv == x \in Real
====
