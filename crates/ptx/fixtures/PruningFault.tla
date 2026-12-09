---- MODULE PruningFault ----
\* State CONSTRAINT raises Assert on x = 2 (FAULT_ASSERT | FAULT_CONSTRAINT) and
\* ACTION_CONSTRAINT divides by zero on x = 1 -> x' = 3 (FAULT_EVAL | FAULT_ACTION_CONSTRAINT),
\* while x = 0 -> x' = 1 is kept and x = 1 -> x' = 4 is pruned cleanly.
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == \/ (x = 0 /\ x' \in {1, 2})
        \/ (x = 1 /\ x' \in {3, 4})
StateCheck == IF x = 2 THEN Assert(FALSE, "state constraint") ELSE x <= 3
ActionCheck == IF x' = 3 THEN (1 \div (x - 1)) > 0 ELSE TRUE
====
