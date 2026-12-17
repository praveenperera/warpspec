---- MODULE R ----
\* Under a VIEW TLC fingerprints only the VIEW but still normalizes every record the state
\* holds, so evaluating from a kept state shows them in normalized order
EXTENDS Naturals, TLC
VARIABLE r
Earlier == [a |-> 1, b |-> 1, z |-> 1]
ASSUME Earlier.a = 1
Init == r = [z |-> 1, a |-> 2]
Next == /\ PrintT(<<"stored", ToString(r)>>)
        /\ r' = [z |-> r.z + 1, a |-> 0]
        /\ PrintT(<<"fresh", ToString(r')>>)
Inv == PrintT(<<"inv", ToString(r)>>) /\ r.z < 3
Al == [z |-> [z |-> r.z, a |-> r.a], a |-> r]
V == r.z
====
