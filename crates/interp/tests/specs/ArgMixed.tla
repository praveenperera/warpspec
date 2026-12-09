---- MODULE ArgMixed ----
EXTENDS Integers
VARIABLE x
Has(T) == 1 \in T
Init == x = 0
Next == x' = x /\ Has({1, "a"})
====
