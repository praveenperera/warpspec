---- MODULE NextAssertBesideConstraint ----
\* Next's own Assert fails computing x = 2, and the CONSTRAINT, which would divide by zero
\* only on x = 2, never raises: TLC exits 14 with the trace x = 0, x = 1
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == Assert(x # 1, "next check") /\ x' = x + 1
Keep == 10 \div (2 - x) > 0
====
