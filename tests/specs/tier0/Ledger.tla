---- MODULE Ledger ----
\* acc[g] is a function on 1..g, a domain that depends on the key: Next raises one entry
\* at a time to 1. TLC: 64 distinct states, 193 generated, depth 7
EXTENDS Naturals
CONSTANT G
VARIABLE acc
Init == acc = [g \in G |-> [n \in 1..g |-> 0]]
Next == \E g \in G : \E n \in 1..g : acc[g][n] < 1 /\ acc' = [acc EXCEPT ![g][n] = @ + 1]
TypeOK == \A g \in G : DOMAIN acc[g] = 1..g
====
