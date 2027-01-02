---- MODULE F ----
EXTENDS TLC, FiniteSets
CONSTANTS a1, a2, a3, a4, a5, b1, b2, b3, b4, b5, c1, c2, c3
VARIABLE s
S == {a1, a2, a3, a4, a5, b1, b2, b3, b4, b5, c1, c2, c3}
Init == s = {}
Next == \E v \in S \ s : s' = s \cup {v}
Perms == Permutations({a1, a2, a3, a4, a5}) \cup Permutations({b1, b2, b3, b4, b5}) \cup Permutations({c1, c2, c3})
====
