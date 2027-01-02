---- MODULE Grows1000 ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Wide == 1..10000
Big == [a : 1..100, b : 1..100]
Pairs == (1..100) \X (1..100)
Even == {2 * i : i \in 1..5000}
S(n) == [i \in 1..n |-> i + x]
Init == x = 0
Next == x < 1000 /\ x' = x + 1
Built == Len([i \in 1..x |-> i * x]) = x
Longer == Append([i \in 1..x |-> i * x], 7)[x + 1] = 7
====
