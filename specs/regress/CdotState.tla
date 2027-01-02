---- MODULE CdotState ----
\* The states the actions of \cdot read: the first starts from the current state, where a
\* variable assigned before the composition holds its current value, and the second, with
\* the conjuncts after it, from the first's successor, one level deeper
EXTENDS Integers, TLC
VARIABLES x, y
Init == x = 0 /\ y = 0
PriorNext == x' = 1 /\ ((x' = x) \cdot TRUE) /\ y' = 0
PriorEnabled == ENABLED (x' = 1 /\ ((x' = x) \cdot TRUE) /\ y' = 0)
KeepsLevel == TLCGet("level")' = TLCGet("level")
LevelNext == /\ x < 4
             /\ y' = y
             /\ (x' = x + 1 /\ KeepsLevel) \cdot (x' = x + 1 /\ KeepsLevel)
             /\ TLCGet("level") = (x + 3) \div 2
AtZero == x = 0
\* the search of ENABLED goes on from a state that leaves y unassigned, until y is read
PartialEnabled == ENABLED ((x' = 5) \cdot (x' = x + 1 /\ y' = 3) /\ y' = 3)
PartialRead == ENABLED ((x' = 5) \cdot (x' = x + 1 /\ y' = y))
PartialUnchanged == ENABLED ((x' = 5) \cdot (x' = x + 1 /\ UNCHANGED y))
====
