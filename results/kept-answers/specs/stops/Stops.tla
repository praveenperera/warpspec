---- MODULE Stops ----
\* Every way a search stops, in a model that SYMMETRY, VIEW and CONSTRAINT each make smaller
EXTENDS Integers, TLC
CONSTANTS a, b
VARIABLES x, n, k
Perms == Permutations({a, b})
View == <<n, k>>
Bound == k = 0
Init == x \in {a, b} /\ n = 0 /\ k = 0
Choose == x' \in {a, b} /\ k' \in {0, 1}
Next == Choose /\ n' = (n + 1) % 4
Ends == n < 3 /\ Choose /\ n' = n + 1
Raises == Choose /\ n' = <<1, 2, 3>>[n + 1]
Small == n < 3
InvRaises == <<1, 2, 3>>[n + 1] > 0
Live == <>[](n >= 0)
Steps == [][n' # n + 5]_<<x, n, k>>
====
