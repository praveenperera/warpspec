---- MODULE PrintBeforeNextError ----
\* Next prints, and raises on a later state while a temporal PROPERTY is checked beside it
EXTENDS Naturals, Sequences, TLC
VARIABLE x
Init == x = 0
Next == PrintT(<<"from", x>>) /\ x' = IF x = 3 THEN Head(<<>>) ELSE x + 1
Reaches == <>(x = 2)
====
