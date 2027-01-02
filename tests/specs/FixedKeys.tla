---- MODULE FixedKeys ----
\* A function of thousands of keys whose body is the same at each
EXTENDS Naturals
VARIABLE n
F(k) == [i \in 1..4096 |-> (i + k) % 3]
Init == n = 0
Next == n < 5 /\ \E j \in 1..3 : F(n)[j] = 1 /\ n' = n + j /\ F(n) # F(n + 1)
====
