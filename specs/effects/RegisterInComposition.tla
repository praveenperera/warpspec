---- MODULE RegisterInComposition ----
\* Each side of a composition adds to a register, which what follows reads after each
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0 /\ TLCSet(1, 0)
Next == x < 4 /\ ((TLCSet(1, TLCGet(1) + 1) /\ x' = x + 1) \cdot (x' = x + 1 /\ TLCSet(1, TLCGet(1) + 10))) /\ PrintT(TLCGet(1))
====
