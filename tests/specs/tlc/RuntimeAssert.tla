---- MODULE RuntimeAssert ----
\* the CONSTRAINT runs TLCGet as the search explores, and its Assert fails on x = 1, which
\* TLC exits 14 for
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Keep == x = 0 \/ Assert(TLCGet("level") < 1, "state check")
====
