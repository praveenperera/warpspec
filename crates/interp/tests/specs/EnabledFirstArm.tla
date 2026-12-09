---- MODULE EnabledFirstArm ----
EXTENDS TLC
VARIABLE x
Init == x = 0
Next == UNCHANGED x
\* the first arm is a witness, so TLC never reaches the second arm's Assert
Inv == ~ENABLED (x' = 0 /\ (x' = 0 \/ Assert(FALSE, "guard")) /\ TRUE)
====
