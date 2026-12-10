---- MODULE LevelEndFan ----
\* The last state of level 2 fans out to 1024 states, which takes both frontiers past a
\* 10 KiB budget as the level ends. It writes TLC's registers, so the run stops there rather
\* than spill. TLC: 2049 distinct, 4096 generated, depth 3
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == \/ x = 0 /\ TLCSet(0, x) /\ x' \in 1..1024
        \/ x = 1024 /\ x' \in 1025..2048
        \/ x \in 1..2048 /\ x # 1024 /\ UNCHANGED x
TypeOK == x \in 0..2048
====
