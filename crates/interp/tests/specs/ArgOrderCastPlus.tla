---- MODULE ArgOrderCastPlus ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == x' = x /\ ((TRUE + 1) = 0)
====
