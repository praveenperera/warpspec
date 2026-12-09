---- MODULE TraceAfterFatal ----
\* Expanding x = 0 queues x = 1, which breaks Inv, before Boom raises: TLC's -continue reports
\* both and stops on the Assert (exit 14) at depth 2, x = 1's, never reaching After's x = 3
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
ToFalse == x = 0 /\ x' = 1
Boom == x = 0 /\ Assert(FALSE, "first fatal") /\ x' = 2
After == x = 0 /\ x' = 3
Next == ToFalse \/ Boom \/ After
Inv == x \notin {1,3}
====
