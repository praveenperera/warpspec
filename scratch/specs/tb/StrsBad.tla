---- MODULE StrsBad ----
EXTENDS Naturals, Integers, Sequences, FiniteSets, TLC
CONSTANT P
VARIABLE x
S == {"a","b","c","d"}
Init == x = [i \in 1..90 |-> "a"]
Next == \E i \in {1, 45, 90}, s \in S : x' = [x EXCEPT ![i] = s]
Inv == ~(x[1] = "d" /\ x[90] = "b")
====
