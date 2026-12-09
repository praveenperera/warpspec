---- MODULE CborSetOrdered ----
EXTENDS Integers, Sequences, SequencesExt, TLC, IOUtils, CBOR, SVG, Statistics
VARIABLE x
ASSUME FromCBOR(<<217, 1, 2>> \o ToCBOR(<<[zz |-> 1, aa |-> "x"], [zz |-> 2, aa |-> 3]>>)) # {}
Init == x = 0
Next == UNCHANGED x
====
