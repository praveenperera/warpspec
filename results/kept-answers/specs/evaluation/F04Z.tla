---- MODULE F04Z ----
EXTENDS Naturals
CONSTANT Most
VARIABLE x
Inc(n) == n + 1
Step(n) == Inc(n)
Init == x = 0
Next == x' = IF x < Most THEN Step(x) ELSE x
Inv == x \in 0..Most
====
