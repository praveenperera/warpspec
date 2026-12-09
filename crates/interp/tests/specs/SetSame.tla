---- MODULE SetSame ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = {1, 2}
Next == x' = 1..2
Inv == ToString(x) = "{1, 2}"
====
