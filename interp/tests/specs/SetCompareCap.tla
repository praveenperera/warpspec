---- MODULE SetCompareCap ----
EXTENDS Integers
VARIABLE x

Init == x = 0
Next == x' = x
Inv == (x \cap {}) = {}
====
