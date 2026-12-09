---- MODULE UnionSetOps ----
EXTENDS FiniteSets
VARIABLE x
U == (SUBSET {2}) \cup (SUBSET {1})
Init == x = <<Cardinality(U \cap SUBSET {1,2}), Cardinality(U \ {{7}}), Cardinality({s \in U : TRUE})>>
Next == UNCHANGED x
Inv == x = <<3, 3, 3>>
====
