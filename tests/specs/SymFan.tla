---- MODULE SymFan ----
\* y counts up to N, and then x becomes b and y either wraps to 0, a SYMMETRY copy of Init's
\* state that breaks Inv and that TLC never checks, or goes on to N + 1, which stays put.
\* N + 2 distinct states, N + 4 generated, depth N + 2
EXTENDS Naturals, TLC
CONSTANTS a, b, N
VARIABLES x, y
TypeOK == x \in {a, b} /\ y \in 0..N + 1
Init == x = a /\ y = 0
Next == \/ y < N /\ y' = y + 1 /\ x' = x
        \/ y = N /\ x' = b /\ y' \in {0, N + 1}
        \/ y = N + 1 /\ UNCHANGED <<x, y>>
Inv == ~(x = b /\ y = 0)
Perms == Permutations({a, b})
====
