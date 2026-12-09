---- MODULE M ----
EXTENDS Helper
VARIABLE x
Hidden == TRUE
Init == x = 0
Next == x' = x
Inv == x = 0 /\ Test
====
