---- MODULE F09 ----
EXTENDS Naturals, FiniteSets
VARIABLE s
Init == s = 1..2
Next == s' = s
Inv == Cardinality(SUBSET ((SUBSET s) \cup (SUBSET s))) = 16
====
