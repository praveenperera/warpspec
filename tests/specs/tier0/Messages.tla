---- MODULE Messages ----
\* A message variable holding records of different shapes, as a network of tagged messages
\* does; the compiled model infers one shape from Init. TLC: 4 distinct states, 13
\* generated, depth 2
EXTENDS Naturals
VARIABLE m
Msgs == {[type |-> "req", id |-> 1], [type |-> "ack"], [type |-> "data", body |-> <<1, 2>>]}
Init == m = [type |-> "none"]
Next == m' \in Msgs
TypeOK == m.type \in {"none", "req", "ack", "data"}
====
