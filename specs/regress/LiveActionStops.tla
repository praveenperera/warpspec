---- MODULE LiveActionStops ----
\* the search stops generating at the first step that violates the [][A]_v property, as
\* TLC does, so the successors after it are not counted
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == \/ x = 0 /\ TLCGet("level") = 1 /\ x' = 1
        \/ x = 0 /\ x' = 2
        \/ UNCHANGED x
Prop == [][x' # 1]_x
====
