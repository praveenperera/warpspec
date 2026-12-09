---- MODULE SymInitWide ----
\* specs/regress/SymSeedOrder.tla with an Init of 1,200 states, more than one chunk of the
\* plain search: Init lists each orbit's member with x = a first, which TLC keeps, and it has
\* one successor where x = b has two, so 600 distinct, 1,200 + 600 generated, depth 1
EXTENDS Naturals, TLC
CONSTANTS a, b
VARIABLES x, y
Init == x \in {a, b} /\ y \in 1..600
Stay == UNCHANGED <<x, y>>
Extra == x = b /\ Stay
Next == Stay \/ Extra
Perms == Permutations({a, b})
TypeOK == x \in {a, b} /\ y \in 1..600
====
