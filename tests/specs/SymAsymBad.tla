---- MODULE SymAsymBad ----
\* Init's state (a, 0) has one successor, (b, 1), a new orbit that breaks Inv, which holds for
\* the other member (a, 1). TLC checks the state it reached and reports Inv at depth 1
EXTENDS Naturals, TLC
CONSTANTS a, b
VARIABLES x, step
TypeOK == x \in {a, b} /\ step \in 0..1
Init == x = a /\ step = 0
Next == step = 0 /\ x' = b /\ step' = 1
Inv == x = a
Perms == Permutations({a, b})
====
