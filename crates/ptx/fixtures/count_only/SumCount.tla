---- MODULE SumCount ----
\* From x = 0 four slots each keep 32767 * 32769 = 2^30 - 1 copies, which `build` packs, and
\* a fifth keeps 5: 2^32 + 1 kept successors of one state, past a u32 count
EXTENDS Naturals
VARIABLE x
Wide == (\E a \in 1..32767 : TRUE) /\ (\E b \in 1..32769 : TRUE)
Init == x = 0
Next ==
    \/ x = 0 /\ Wide /\ x' = 1
    \/ x = 0 /\ Wide /\ x' = 2
    \/ x = 0 /\ Wide /\ x' = 3
    \/ x = 0 /\ Wide /\ x' = 4
    \/ x = 0 /\ (\E c \in 1..5 : TRUE) /\ x' = 5
Inv == x < 5
====
