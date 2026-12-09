---- MODULE M ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Keep(a,b) == a
P == TRUE \/ <>((1 \div 0) = 1)
====
