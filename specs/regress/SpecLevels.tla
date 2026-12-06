---- MODULE SpecLevels ----
\* SPECIFICATION conjuncts split by SANY's level: ENABLED Next and a call whose action
\* argument the body never reads are state predicates, conjoined into Init, and <<Next>>_x
\* is an action outside [][Next]_x
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = 1
Ignore(a) == x = 0
EnabledSpec == Init /\ ENABLED Next
AngleSpec == Init /\ <<Next>>_x
IgnoreSpec == Init /\ Ignore(x' = 1) /\ [][Next]_x
====
