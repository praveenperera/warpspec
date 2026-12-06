---- MODULE M ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x
CONSTANTS m, t
Inv == ~({t, m} \subseteq 1..2)
====
