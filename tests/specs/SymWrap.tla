---- MODULE SymWrap ----
\* y counts up to N and then wraps to 0 with x = b. Under the symmetry the wrapped state is a
\* copy of Init, so TLC never checks it, and Inv, which it breaks, holds: N + 1 distinct states,
\* N + 2 generated, depth N + 1
EXTENDS Naturals, TLC
CONSTANTS a, b, N
VARIABLES x, y
TypeOK == x \in {a, b} /\ y \in 0..N
Init == x = a /\ y = 0
Next == \/ y < N /\ y' = y + 1 /\ x' = x
        \/ y = N /\ y' = 0 /\ x' = b
Inv == ~(x = b /\ y = 0)
Perms == Permutations({a, b})
====
