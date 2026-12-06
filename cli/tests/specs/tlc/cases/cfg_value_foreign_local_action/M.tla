---- MODULE M ----
EXTENDS Helper
VARIABLE x
Init == x = 0
Next == x' = IF Test(x) THEN x ELSE 1
Inv == x = 0
====
