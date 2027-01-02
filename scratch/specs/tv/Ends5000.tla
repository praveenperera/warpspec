---- MODULE Ends5000 ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Wide == 1..10000
Big == [a : 1..100, b : 1..100]
Pairs == (1..100) \X (1..100)
Even == {2 * i : i \in 1..5000}
S(n) == [i \in 1..n |-> i + x]
Init == x = 5000 - 3
Next == x < 5000 /\ x' = x + 1
Size == Cardinality((1..x) \ {3, x}) = x - 2
Within == 1..x \subseteq 0..(x + 1) /\ (1..x) \cup {0} = 0..x
Map == Cardinality({i * 2 : i \in 1..x}) = x
Filter == {i \in 1..x : i > x - 2} = {x - 1, x}
Negative == Cardinality((0 - x)..x) = 2 * x + 1 /\ (0 - 5) \in (0 - x)..x
Empty == (x + 1)..x = {} /\ (x + 300)..1 = {}
====
