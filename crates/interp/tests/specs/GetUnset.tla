---- MODULE GetUnset ----
EXTENDS TLC
VARIABLE x
Init == x = 0
Next == x' = TLCGet(0)
====
