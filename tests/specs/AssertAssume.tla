---- MODULE AssertAssume ----
EXTENDS TLC, Naturals
VARIABLE x
ASSUME Assert(FALSE, "bad assumption")
Init == x = 0
Next == x' = 1 - x
====
