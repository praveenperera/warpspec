---- MODULE SimRegisterPrefix ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0 /\ TLCSet(0, 0)
Next == (x = 0 /\ TLCGet(0) # 1 /\ TLCSet(0, 1) /\ x' = 1)
        \/ (x = 1 /\ TLCSet(0, 2) /\ Assert(x # 1, "fail in the second step") /\ x' = 2)
====
