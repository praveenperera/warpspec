---- MODULE InitInvErr ----
EXTENDS Integers
VARIABLE x
Init == x \in {0, 1, 2}
Next == x' = x
Inv == IF x = 1 THEN x \div 0 = 1 ELSE TRUE
====
