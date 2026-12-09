---- MODULE SymOwner ----
\* [][A]_v properties under a SYMMETRY, which the CPU's liveness pass checks over the
\* reduced graph
EXTENDS Naturals, TLC
CONSTANTS A, B
VARIABLES owner, n
Init == owner \in {A, B} /\ n = 0
Next == n < 3 /\ owner' \in {A, B} /\ n' = n + 1
Spec == Init /\ [][Next]_<<owner, n>>
Perms == Permutations({A, B})
\* only the identity, so the reduction's group of moves is empty
One == Permutations({A})
Owned == [][owner' \in {A, B}]_<<owner, n>>
Stays == [][owner' = owner]_<<owner, n>>
====
