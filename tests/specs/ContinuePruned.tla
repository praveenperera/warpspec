---- MODULE ContinuePruned ----
\* each step is generated twice, through either disjunct, and the CONSTRAINT prunes x = 3,
\* so TLC -continue checks and reports that pruned state once for each copy
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == (TRUE \/ TRUE) /\ x' = x + 1
Bound == x <= 2
\* not a bound on x, so x = 3 stays a pruned successor rather than leave the encoding
Small == x * x < 4
====
