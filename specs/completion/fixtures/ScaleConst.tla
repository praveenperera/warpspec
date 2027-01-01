---- MODULE ScaleConst ----
EXTENDS Naturals, FiniteSets
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == \/ x' = (x + 1) % 12 /\ UNCHANGED y
        \/ y' = (y + 1) % 12 /\ UNCHANGED x
Safe == Cardinality({k \in 1..8 : k + 1 > 1}) = 8
More == Cardinality({k \in 1..8 : k + 2 > 2}) = 8
Last == Cardinality({k \in 1..8 : k + 3 > 3}) = 8
====
