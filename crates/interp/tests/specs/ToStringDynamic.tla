---- MODULE ToStringDynamic ----
EXTENDS Integers, TLC
VARIABLE x

Init == x = 0
Next == UNCHANGED x
\* TLC lists Nat \ {x} to write it, which fails, rather than write it as an expression
Inv == ToString(Nat \ {x}) # ""
====
