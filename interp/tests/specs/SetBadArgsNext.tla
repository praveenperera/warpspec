---- MODULE SetBadArgsNext ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == x' = x /\ TLCSet(-1, Assert(FALSE, "rhs"))
====
