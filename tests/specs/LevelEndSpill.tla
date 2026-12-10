---- MODULE LevelEndSpill ----
\* The last chunk of level 2 queues 1024 states, which takes both frontiers past a 12 KiB
\* budget only after the level's last check. TLC: 2049 distinct, 3073 generated, depth 3
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == \/ x = 0 /\ x' \in 1..1024
        \/ x \in 1..1024 /\ x' = x + 1024
        \/ x \in 1025..2048 /\ UNCHANGED x
TypeOK == x \in 0..2048
====
