---- MODULE InitTemporalFault ----
EXTENDS Naturals
VARIABLE x
Init == x = 0 \/ x = (2 \div 0)
Next == UNCHANGED x
P == <>((1 \div x) = 0)
====
