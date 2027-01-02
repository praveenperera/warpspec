---- MODULE Chosen ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Wide == 1..10000
Big == [a : 1..100, b : 1..100]
Pairs == (1..100) \X (1..100)
Even == {2 * i : i \in 1..5000}
S(n) == [i \in 1..n |-> i + x]
Init == x = 1
Next == x < 4 /\ x' = x + 1
Integer == (CHOOSE y \in Wide : y > 9990 + x) = 9991 + x
Gaps == (CHOOSE y \in Even : y > 9000 + 2 * x) = 9002 + 2 * x
Record == (CHOOSE e \in Big : e.a = 3 /\ e.b > x).b = x + 1
Pair == (CHOOSE p \in Pairs : p[1] + p[2] = 150 + x) = <<50 + x, 100>>
Later == (CHOOSE y \in Wide : y = 5 + x \/ 10 \div (y - 50) = 77) = 5 + x
====
