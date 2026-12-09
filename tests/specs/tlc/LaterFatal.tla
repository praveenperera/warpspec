---- MODULE LaterFatal ----
\* Boom raises expanding x = 0 before Later emits x = 2, on which Inv fails to evaluate: TLC's
\* -continue stops on the Assert (exit 14), not the evaluation error after it
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Boom == x = 0 /\ Assert(FALSE, "first fatal") /\ x' = 1
Later == x = 0 /\ x' = 2
Next == Boom \/ Later
Inv == 1 \div (2-x) >= 0
====
