---- MODULE SetStrArgsNext ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == x' = x /\ TLCSet("bad", Assert(FALSE, "rhs"))
====
