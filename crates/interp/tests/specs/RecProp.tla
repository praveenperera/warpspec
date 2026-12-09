---- MODULE RecProp ----
VARIABLE x
Init == x = 0
Next == UNCHANGED x
RECURSIVE R
R == [](x = 0) /\ R
====
