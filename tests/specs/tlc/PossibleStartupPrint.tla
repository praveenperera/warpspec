---- MODULE PossibleStartupPrint ----
\* TLC computes Once at startup, printing once, and the _POSSIBLE predicate reads its value
EXTENDS TLC
VARIABLE x
Once == PrintT("once")
Init == x = 0
Next == UNCHANGED x
Witness == x = 0 /\ Once
====
