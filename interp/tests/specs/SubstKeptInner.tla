---- MODULE SubstKeptInner ----
EXTENDS Naturals
VARIABLES x, C
Twice == C + C
Step == x' = Twice /\ C' = x' + 1 /\ C' + C = Twice + x' - x
====
