---- MODULE X06 ----
EXTENDS Naturals, FiniteSets
VARIABLE edges
Init == edges \in {E \in SUBSET (SUBSET (1..2)) : \A e \in E : 6 \div Cardinality(e) = 3}
Next == UNCHANGED edges
====
