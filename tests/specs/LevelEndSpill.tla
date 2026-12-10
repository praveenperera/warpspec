---- MODULE LevelEndSpill ----
\* Level 1's two states fan out to 4096 states, which take the dense bitmap and the packed
\* next level past a 6 KiB budget only once the level ends. TLC: 4099 distinct, 8195
\* generated, depth 3
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == \/ x = 0 /\ x' \in 1..2
        \/ x = 1 /\ x' \in 2049..4096
        \/ x = 2 /\ x' \in 4097..6144
        \/ x \in 2049..6144 /\ UNCHANGED x
TypeOK == x \in 0..6144
====
