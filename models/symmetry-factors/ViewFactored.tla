---- MODULE ViewFactored ----
EXTENDS TLC
CONSTANTS a1, a2, b1, b2
VARIABLES x, y
Init == x \in {a1, a2} /\ y \in {b1, b2}
Next == x' \in {a1, a2} /\ y' \in {b1, b2}
Perms == Permutations({a1, a2}) \cup Permutations({b1, b2})
View == <<x, y>>
====
