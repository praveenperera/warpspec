---- MODULE ChiSquareZero ----
EXTENDS Integers, Sequences, SequencesExt, TLC, IOUtils, CBOR, SVG, Statistics
VARIABLE x
ASSUME ChiSquare(<<1, 2>>, <<0, 0>>, "0.05") = FALSE
Init == x = 0
Next == UNCHANGED x
====
