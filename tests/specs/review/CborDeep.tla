---- MODULE CborDeep ----
EXTENDS Integers, Sequences, SequencesExt, TLC, IOUtils, CBOR, SVG, Statistics
VARIABLE x
D(n) == [i \in 1 .. n |-> 129] \o <<0>>
ASSUME FromCBOR(D(512)) = FromCBOR(D(512))
Init == x = 0
Next == UNCHANGED x
====
