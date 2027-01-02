---- MODULE RegisterBreaksInvariant ----
\* A register reaching its bound violates the invariant, which prints it at every state
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0 /\ TLCSet(1, 1)
Next == x' = (x + 1) % 6 /\ TLCSet(1, TLCGet(1) * 2)
Inv == PrintT(<<"register", 1, TLCGet(1)>>) /\ TLCGet(1) < 9
====
