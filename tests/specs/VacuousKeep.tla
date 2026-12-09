---- MODULE VacuousKeep ----
\* A CONSTRAINT that is always TRUE prunes nothing, so ENABLED Next has no
\* pruned successor to miss
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = 0
Keep == TRUE
Inv == ENABLED Next
====
