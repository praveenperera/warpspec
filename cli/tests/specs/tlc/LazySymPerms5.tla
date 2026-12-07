---- MODULE LazySymPerms5 ----
EXTENDS Naturals, FiniteSets, TLC
CONSTANTS a, b, c, d, e
VARIABLE x
S == {a, b, c, d, e}
Sym == Permutations(S)
Init == x \in S
Next == x' \in S
Inv == TRUE
====
