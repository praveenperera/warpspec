---- MODULE SetCompareSub ----
EXTENDS Integers
VARIABLE x

Init == x = 0
Next == x' = x
Inv == {} \subseteq x
====
