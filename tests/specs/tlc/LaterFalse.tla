---- MODULE LaterFalse ----
\* Boom raises expanding x = 0 before Later emits x = 2, which breaks Inv: TLC's -continue
\* stops on the Assert (exit 14) and never checks x = 2
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Boom == x = 0 /\ Assert(FALSE, "first fatal") /\ x' = 1
Later == x = 0 /\ x' = 2
Next == Boom \/ Later
Inv == x # 2
====
