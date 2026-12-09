---- MODULE SymWide ----
\* a SYMMETRY over eight model values, whose group has 40,320 permutations
EXTENDS TLC
CONSTANTS a, b, c, d, e, f, g, h
VARIABLE x
Init == x \in {a, b, c, d, e, f, g, h}
Next == x' \in {a, b, c, d, e, f, g, h}
Sym == Permutations({a, b, c, d, e, f, g, h})
====
