---- MODULE ContinueKinds ----
\* Boom's Assert fails expanding x = 1 and Inv fails to evaluate on x = 3, a successor of
\* x = 2: both as level 2 is expanded, where TLC meets x = 1 first, so its -continue stops on
\* the Assert (exit 14)
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
A == x = 0 /\ x' = 1
B == x = 0 /\ x' = 2
Boom == x = 1 /\ Assert(FALSE, "boom") /\ x' = x
C == x = 2 /\ x' = 3
Next == A \/ B \/ Boom \/ C
Inv == (3 \div (3 - x)) > 0
====
