---- MODULE InitPropertyFault ----
EXTENDS Naturals
VARIABLE x
Init == x = 0 \/ x = (1 \div 0)
Next == UNCHANGED x
Prop == x # 0
====
