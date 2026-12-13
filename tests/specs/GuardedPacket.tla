---- MODULE GuardedPacket ----
EXTENDS Naturals
CONSTANT Keys
Choices == {2}
VARIABLE packets
Init == packets = {[tag |-> "request", low |-> 1]}
Next == \E p \in packets :
          /\ p \in packets
          /\ p.tag = "request"
          /\ packets' = {[tag |-> "answer", data |-> {i \in Keys : i > p.low}, count |-> 1]}
TypeOK == packets \subseteq ([tag : {"request"}, low : 0..3] \cup
                            [tag : {"answer"}, data : SUBSET (1..3), count : Nat])
====
