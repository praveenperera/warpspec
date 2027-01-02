---- MODULE Strs ----
EXTENDS Naturals, Integers, Sequences, FiniteSets, TLC
CONSTANT P
VARIABLE x
S == {"a","b","c","d"}
Init == x = [i \in 1..90 |-> IF i % 2 = 0 THEN "a" ELSE "c"]
Next == \E i \in {1, 45, 90}, s \in S : x' = [x EXCEPT ![i] = s]
Inv == \A i \in 1..90 : x[i] \in S
====
