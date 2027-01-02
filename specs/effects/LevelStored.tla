---- MODULE LevelStored ----
\* States that hold the level and a register's value, both past the room an open bound gets
EXTENDS Naturals, TLC
VARIABLES n, seen
Init == n = 0 /\ seen = 0 /\ TLCSet(1, 1000)
Next == /\ n < 40
        /\ n' = n + 1
        /\ seen' = TLCGet("level") * 100 + TLCGet(1)
        /\ TLCSet(1, TLCGet(1) + 1)
Inv == seen # 7
====
