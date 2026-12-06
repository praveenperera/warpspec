---- MODULE EnabledLaterArm ----
EXTENDS TLC
VARIABLE x
Init == x = 0
Next == UNCHANGED x
\* the first arm's witness fails FALSE, so TLC tries the second arm and raises its Assert
Inv == ~ENABLED (x' = 0 /\ (x' = 0 \/ Assert(FALSE, "guard")) /\ FALSE)
====
