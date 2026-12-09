---- MODULE M ----
VARIABLE x
Sub(i) == TRUE
Init == x = 0
Next == x' = IF Sub(0) THEN x ELSE 1
Inv == x = 0
====
