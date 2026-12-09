---- MODULE ConstraintAssert ----
\* an Assert in a CONSTRAINT or an ACTION_CONSTRAINT fails on the successor x = 2, which TLC
\* exits 14 for
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
StepCheck == Assert(x' # 2, "step check")
Keep == Assert(x # 2, "state check")
====
