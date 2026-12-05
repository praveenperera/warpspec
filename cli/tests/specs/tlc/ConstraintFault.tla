---- MODULE ConstraintFault ----
\* The CONSTRAINT or the ACTION_CONSTRAINT raises an error on the x = 1 Next builds, which TLC
\* counts as generated and ends its trace at, before any _POSSIBLE predicate reads the step
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == IF x < 2 THEN x' = x + 1 ELSE x' = x
CheckState == IF x = 1 THEN Assert(FALSE, "state constraint") ELSE TRUE
CheckAction == IF x' = 1 THEN Assert(FALSE, "action constraint") ELSE TRUE
ActionErr == IF x' = 1 THEN Assert(FALSE, "action possible") ELSE TRUE
====
