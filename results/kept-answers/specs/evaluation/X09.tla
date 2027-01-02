---- MODULE X09 ----
EXTENDS Naturals, FiniteSets
VARIABLE s
Init == s = 1..3
Next == s' = s
Inv == Cardinality(SUBSET ((SUBSET s) \cup (SUBSET s))) = 256
====
