---- MODULE RegisterSimulation ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0 /\ TLCSet(0, 0)
Next == (x = 0 /\ x' = 1)
        \/ (x = 1 /\ x' = 1 \div (1 - TLCGet(0)) /\ TLCSet(0, 1)
            /\ Assert(TLCGet(0) = 0, "after the write"))
====
