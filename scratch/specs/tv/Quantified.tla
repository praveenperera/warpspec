---- MODULE Quantified ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Wide == 1..10000
Big == [a : 1..100, b : 1..100]
Pairs == (1..100) \X (1..100)
Even == {2 * i : i \in 1..5000}
S(n) == [i \in 1..n |-> i + x]
Init == x = 1
Next == x < 4 /\ x' = x + 1
Some == \E y \in Wide : y = 9000 + x
All == \A y \in Wide : y + x > x
Negative == \E y \in (-6000)..6000 : y = -5990 - x
Gaps == \E y \in Even : y = 9000 + 2 * x
Record == \E e \in Big : e.a = 2 /\ e.b = 96 + x
Pair == \E <<a, b>> \in Pairs : a = x /\ b = 101 - a
Two == \E y \in Wide, z \in 1..4 : y = 9000 + x /\ z = x
Member == x \in Wide /\ {x, x + 9000} \subseteq Wide
====
