---- MODULE SpillTrace ----
\* Walks a 61 x 61 grid one step at a time from a corner. The far corner fails the
\* invariant 120 steps deep, past 3,721 states: more than a 16-bucket compact set holds,
\* so the search fills or spills its set long before it finds the violation
EXTENDS Naturals

VARIABLES x, y

TypeOK == x \in 0..60 /\ y \in 0..60

NotFar == ~(x = 60 /\ y = 60)

Init == x = 0 /\ y = 0

Next == \/ x < 60 /\ x' = x + 1 /\ UNCHANGED y
        \/ y < 60 /\ y' = y + 1 /\ UNCHANGED x
====
