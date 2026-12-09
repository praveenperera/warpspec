---- MODULE M ----
EXTENDS Naturals, Sequences, FiniteSets, TLC
VARIABLE x
Init == x = 0
Next == x' = 1
Pass(v) == v
Inv == [i \in DOMAIN (CHOOSE f \in ([{} -> {0}] \cap {[i \in {} |-> 0]}): x = x) |-> x] \notin [a: {0}]
====
