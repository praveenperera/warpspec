---- MODULE TinyLevels ----
EXTENDS Naturals
VARIABLES tick, side
Init == tick = 0 /\ side = 0
Next == \/ tick < 10000 /\ tick' = tick + 1 /\ side' \in 0..1
        \/ UNCHANGED <<tick, side>>
TypeOK == tick \in 0..10000 /\ side \in 0..1
Spec == Init /\ [][Next]_<<tick, side>>
====
