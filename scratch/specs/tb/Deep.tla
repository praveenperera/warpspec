---- MODULE Deep ----
EXTENDS Naturals, Integers, Sequences, FiniteSets, TLC
CONSTANT P
VARIABLE x
Init == x = <<[i \in 1..70 |-> i], {[i \in 1..66 |-> i % 2]}, [f |-> [i \in 0..70 |-> "q"]]>>
Next == \E j \in {1, 66} : x' = [x EXCEPT ![1][j] = (@ + 1) % 3, ![3].f[j] = IF @ = "q" THEN "r" ELSE "q"]
Inv == Cardinality(x[2]) = 1
====
