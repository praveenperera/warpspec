---- MODULE InitErr ----
EXTENDS Integers
VARIABLE x
Init == x \in {0, 1, 2} /\ (x = 1 => 1 \div 0 = 0)
Next == x' = x
====
