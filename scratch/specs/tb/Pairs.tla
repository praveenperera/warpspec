---- MODULE Pairs ----
EXTENDS Naturals, Integers, Sequences, FiniteSets, TLC
CONSTANT P
VARIABLE x
Init == x = {<<i, i % 3>> : i \in 1..80}
Next == \E i \in {1, 40, 80} : x' = IF <<i, i % 3>> \in x THEN x \ {<<i, i % 3>>} ELSE x \cup {<<i, i % 3>>}
Inv == Cardinality(x) >= 77
====
