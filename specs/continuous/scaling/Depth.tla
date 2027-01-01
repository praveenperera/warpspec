---- MODULE Depth ----
EXTENDS Naturals
CONSTANT Last
VARIABLE x
Init == x = 0
Next == x' = IF x < Last THEN x + 1 ELSE 0
Bounded == x \in 0..Last
====
