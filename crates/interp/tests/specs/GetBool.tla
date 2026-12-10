---- MODULE GetBool ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == x' = TLCGet(TRUE)
====
