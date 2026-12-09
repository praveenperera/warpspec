---- MODULE GrowingDomains ----
\* acc[g][n]: each key's inner function gains keys as Next runs, up to g of them, so the
\* inner domains differ by key and grow from {}, which the compiled model's encoding does
\* not hold. TLC: 28 distinct states, 58 generated, depth 4
EXTENDS Naturals, FiniteSets
CONSTANT G
VARIABLE acc
Init == acc = [g \in G |-> [n \in {} |-> 0]]
Grow(g) == /\ Cardinality(DOMAIN acc[g]) < g
           /\ \E n \in 1..3 \ DOMAIN acc[g] :
                 acc' = [acc EXCEPT ![g] = [k \in DOMAIN @ \cup {n} |-> IF k = n THEN g ELSE @[k]]]
Next == \E g \in G : Grow(g)
TypeOK == \A g \in G : \A n \in DOMAIN acc[g] : acc[g][n] = g
====
