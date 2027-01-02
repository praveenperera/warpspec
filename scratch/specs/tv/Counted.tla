---- MODULE Counted ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Wide == 1..10000
Big == [a : 1..100, b : 1..100]
Pairs == (1..100) \X (1..100)
Even == {2 * i : i \in 1..5000}
S(n) == [i \in 1..n |-> i + x]
Init == x = 0
Next == x' = (x + 1) % 3
Interval == Cardinality(1..5000000) + x = 5000000 + x
Below == Cardinality((-2000000000)..(-1)) + x = 2000000000 + x
Power == Cardinality(SUBSET (1..17)) + x = 131072 + x
Powers == Cardinality(SUBSET (1..30)) + x = 1073741824 + x
Nested == Cardinality(SUBSET SUBSET {1, 2}) + x = 16 + x
Functions == Cardinality([1..7 -> 1..10]) + x = 10000000 + x
OneValue == Cardinality([SUBSET (1..40) -> {3}]) + x = 1 + x
NoKeys == Cardinality([{} -> SUBSET (1..40)]) + x = 1 + x
Product == Cardinality((1..3000) \X (1..3000)) + x = 9000000 + x
NoPart == Cardinality({} \X SUBSET (1..40)) + x = 0 + x
Records == Cardinality([b : 1..3000, a : 1..3000]) + x = 9000000 + x
Inside == Cardinality([a : SUBSET (1..10), b : [1..3 -> 1..10]]) + x = 1024000 + x
====
