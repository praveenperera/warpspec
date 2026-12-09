---- MODULE CborSetUnordered ----
EXTENDS Integers, Sequences, SequencesExt, TLC, IOUtils, CBOR, SVG, Statistics
VARIABLE x
ASSUME FromCBOR(<<217, 1, 2>> \o ToCBOR(<<[zz |-> "x", aa |-> 1], [zz |-> 3, aa |-> 2]>>)) # {}
Init == x = 0
Next == UNCHANGED x
====
