---- MODULE M ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 2
Inv == (x = 0) \/ ~({{TRUE, 1}} \subseteq {{0}})
====
