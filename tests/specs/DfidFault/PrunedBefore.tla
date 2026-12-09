---- MODULE PrunedBefore ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Far == x = 0 /\ x' = 5
Crash == x = 0 /\ Assert(FALSE, "boom") /\ x' = 2
Near == x = 0 /\ x' = 1
Next == Far \/ Crash \/ Near
Small == x < 5
====
