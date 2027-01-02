---- MODULE Recs ----
EXTENDS Naturals, Integers, Sequences, FiniteSets, TLC
CONSTANT P
VARIABLE x
Init == x = [i \in 1..70 |-> [b |-> i % 2 = 0, a |-> i, c |-> <<"s", i * 1000>>]]
Next == \E i \in {1, 35, 70} : x' = [x EXCEPT ![i].a = (@ % 3) + 1, ![i].b = ~@, ![i].c[1] = IF @ = "s" THEN "t" ELSE "s"]
Inv == \A i \in 1..70 : x[i].c[2] = i * 1000
====
