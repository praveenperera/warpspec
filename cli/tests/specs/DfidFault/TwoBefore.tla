---- MODULE TwoBefore ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
G1 == x = 0 /\ x' = 5
G2 == x = 0 /\ x' = 6
Crash == x = 0 /\ Assert(FALSE, "boom") /\ x' = 2
G3 == x = 0 /\ x' = 7
Next == G1 \/ G2 \/ Crash \/ G3
====
