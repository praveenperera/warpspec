---- MODULE LevelEndFan ----
\* The last state of level 1 fans out to 4096 states, which take the dense bitmap and the
\* packed next level past a 6 KiB budget. It writes TLC's registers, so the run stops there
\* rather than spill. TLC: 4099 distinct, 8196 generated, depth 3
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == \/ x = 0 /\ TLCSet(0, x) /\ x' \in 1..2
        \/ x = 2 /\ x' \in 4097..8192
        \/ x = 1 /\ UNCHANGED x
        \/ x \in 4097..8192 /\ UNCHANGED x
TypeOK == x \in 0..8192
====
