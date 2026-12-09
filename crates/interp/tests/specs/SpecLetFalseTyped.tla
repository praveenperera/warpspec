---- MODULE SpecLetFalseTyped ----
\* TLC sees through the LET and stops on FALSE (exit 151); with an invariant the
\* compiled tiers once compiled the spec and passed
EXTENDS Naturals
VARIABLE x
TypeOK == x \in 0..1
Spec == (x = 0) /\ [][x' = x]_x /\ (LET F == FALSE IN F)
====
