---- MODULE Ring ----
\* a message is taken out of one entry of a local copy and put in another
EXTENDS Naturals, Sequences, FiniteSets, TLC
VARIABLES msgs, n
Init == msgs = [i \in 1..3 |-> {i}] /\ n = 0
Next == n < 4 /\ n' = n + 1 /\ \E i \in 1..3 : \E id \in msgs[i] :
  LET rest == [msgs EXCEPT ![i] = @ \ {id}] IN msgs' = [rest EXCEPT ![(i % 3) + 1] = @ \cup {id}]
Inv == \A i \in 1..3 : Cardinality(msgs[i]) <= 3
====
