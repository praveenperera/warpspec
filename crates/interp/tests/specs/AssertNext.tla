---- MODULE AssertNext ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == Assert(x = 1, "bad") /\ UNCHANGED x
====
