---- MODULE Doubled ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Wide == 1..10000
Big == [a : 1..100, b : 1..100]
Pairs == (1..100) \X (1..100)
Even == {2 * i : i \in 1..5000}
S(n) == [i \in 1..n |-> i + x]
RECURSIVE D(_, _)
D(s, n) == IF n = 0 THEN s ELSE D(s \o s, n - 1)
Init == x = 0
Next == x' = (x + 1) % 3
Inv == Len(D(<<1>>, 13)) + x = 8192 + x
====
