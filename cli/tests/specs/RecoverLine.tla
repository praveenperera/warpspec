---- MODULE RecoverLine ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = IF x < 20 THEN x + 1 ELSE x
Inv == x <= 20
====
