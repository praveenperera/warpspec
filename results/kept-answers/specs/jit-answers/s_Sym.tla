---- MODULE s_Sym ----
EXTENDS TLC
CONSTANT P
VARIABLE y
Perms == Permutations(P)
Init == Perms # {} /\ y \in P
Next == \E p \in P : y' = p
====
