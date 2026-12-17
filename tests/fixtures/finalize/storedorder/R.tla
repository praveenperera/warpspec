---- MODULE R ----
\* A record a state holds is normalized when TLC fingerprints the state, after a, b and z
\* were interned in that order; a successor not yet fingerprinted and an ALIAS record keep
\* their written order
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
====
