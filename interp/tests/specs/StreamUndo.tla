---- MODULE StreamUndo ----
\* successors assigned in place and unassigned on the way back: x' set in one disjunct is
\* unset before the next tries it, and a pruned, a seen and a kept successor are each shown
\* in a trace from where the enumeration held them
EXTENDS Naturals
VARIABLES x, y, z
Init == x = 0 /\ y = 0 /\ z = 0
Next == \/ /\ x' \in {x, x + 1}
           /\ \/ y' = y + 1 /\ z' = z
              \/ y' = y /\ z' \in {0, 1}
        \/ /\ y' = y
           /\ x' = x
           /\ z' = 1 - z
Bound == x < 3 /\ y < 3
Small == x + y + z < 4
NoThree == x # 3
Grows == [][x' >= x /\ z' >= z]_<<x, z>>
====
