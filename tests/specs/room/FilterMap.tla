---- MODULE FilterMap ----
EXTENDS Naturals, FiniteSets
VARIABLES msgs, n
Init == msgs = [i \in 1..3 |-> {i}] /\ n = 0
Next == n < 4 /\ n' = n + 1 /\ \E i \in 1..3 : \E id \in msgs[i] :
  LET rest == [msgs EXCEPT ![i] = {j \in {(k % 3) + 1 : k \in @} : j # id}] IN msgs' = [rest EXCEPT ![(i % 3) + 1] = @ \cup {id}]
Inv == \A i \in 1..3 : Cardinality(msgs[i]) <= 3
====
