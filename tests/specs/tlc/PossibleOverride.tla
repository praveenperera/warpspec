---- MODULE PossibleOverride ----
\* the cfg's overrides of INIT and NEXT, whose states and steps TLC evaluates the _POSSIBLE
\* predicates on
EXTENDS Naturals
VARIABLE x
Init == x = 0
OtherInit == x = 1
Next == UNCHANGED x
OtherNext == x < 2 /\ x' = x + 1
Zero == x = 0
Two == x = 2
====
