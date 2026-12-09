---- MODULE M ----
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Sub(i) == TRUE
Inv == Sub(0)

====
