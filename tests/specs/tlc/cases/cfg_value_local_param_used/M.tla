---- MODULE M ----
EXTENDS Helper
VARIABLE x
Hidden(a) == TRUE
Init == x = 0
Next == x' = x
Inv == ~Hidden(x) /\ ~Test(x)
====
