---- MODULE Narrowed ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Wide == 1..10000
Big == [a : 1..100, b : 1..100]
Pairs == (1..100) \X (1..100)
Even == {2 * i : i \in 1..5000}
S(n) == [i \in 1..n |-> i + x]
Init == x = 0
Next == x' = (x + 1) % 3
Some == \E F \in {E \in SUBSET (1..21) : \A e \in E : e <= 3} : Cardinality(F) = x + 1
Both == Cardinality({E \in SUBSET (1..18) : (\A e \in E : e > 8) /\ \A e \in E : e % 2 = 0}) = 32
First == (CHOOSE F \in {E \in SUBSET (1..21) : \A e \in E : e > 19} : Cardinality(F) = 1) = {20}
Empty == {E \in SUBSET (1..18) : \A e \in E : e > 18} = {{}}
====
