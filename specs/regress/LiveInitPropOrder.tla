---- MODULE LiveInitPropOrder ----
\* the first initial property is false on x = 0 before the second raises an error there
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == TLCGet("level") > 0 /\ UNCHANGED x
First == x # 0
Later == IF x = 0 THEN Assert(FALSE, "later check") ELSE TRUE
Live == <>(x = 1)
====
