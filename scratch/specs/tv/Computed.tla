---- MODULE Computed ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Wide == 1..10000
Big == [a : 1..100, b : 1..100]
Pairs == (1..100) \X (1..100)
Even == {2 * i : i \in 1..5000}
S(n) == [i \in 1..n |-> i + x]
Init == x = 1
Next == x < 4 /\ x' = x + 1
Filter == Cardinality({y \in Wide : y % 5000 = x}) = 2
Records == Cardinality({e \in Big : e.a = x}) = 100
Pair == Cardinality({p \in Pairs : p[1] + p[2] = 100 + x}) = 101 - x
Map == Cardinality({y \div (1000 * x) : y \in Wide}) < 12
Union == Cardinality(Wide \cup {x}) = 10000
Minus == Cardinality(Pairs \ {<<x, x>>, <<0, x>>}) = 9999
Within == (Wide \ {x}) \subseteq Wide /\ ~(Wide \subseteq (Wide \ {x}))
Differs == Wide # {x}
====
