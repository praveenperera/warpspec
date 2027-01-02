---- MODULE F22 ----
EXTENDS Integers
VARIABLE x
Init == x = 1073741824
Next == x' = x * 2
Inv == x > 0
====
