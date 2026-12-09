---- MODULE KeepInterval ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 1..2
Next == UNCHANGED x
Inv == ToString(x) = "{1, 2}"
====
