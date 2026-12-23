---- MODULE LevelEndSpill ----
\* Level 1's 16 states fan out to 4080 states, which take the dense bitmap and the packed
\* next level past a 6 KiB budget only once the level ends. TLC: 4097 distinct, 8177
\* generated, depth 3
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == \/ x = 0 /\ x' \in 1..16 /\ UNCHANGED y
        \/ x > 0 /\ y = 0 /\ y' \in 1..255 /\ UNCHANGED x
        \/ y > 0 /\ UNCHANGED <<x, y>>
TypeOK == x \in 0..16 /\ y \in 0..255
====
