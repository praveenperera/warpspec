---- MODULE F ----
EXTENDS TLC, FiniteSets
CONSTANTS a1, a2, a3, a4, b1, b2, b3, b4, c1, c2, c3, c4, d1, d2, d3
VARIABLE s
S == {a1, a2, a3, a4, b1, b2, b3, b4, c1, c2, c3, c4, d1, d2, d3}
Init == s = {}
Next == \E v \in S \ s : s' = s \cup {v}
Perms == Permutations({a1, a2, a3, a4}) \cup Permutations({b1, b2, b3, b4}) \cup Permutations({c1, c2, c3, c4}) \cup Permutations({d1, d2, d3})
====
