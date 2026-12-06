---- MODULE M ----
VARIABLE x
Init == x = 0
Next == x' = x
I == INSTANCE Helper
Inv == FALSE
====
