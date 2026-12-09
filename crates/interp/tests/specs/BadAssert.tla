---- MODULE BadAssert ----
EXTENDS TLC
VARIABLE x
Init == x = 0
Next == x' = x /\ Assert(1, "bad")
====
