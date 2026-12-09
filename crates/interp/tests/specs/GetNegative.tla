---- MODULE GetNegative ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == x' = TLCGet(-1)
====
