---- MODULE SetToSeqInterned ----
EXTENDS Integers, Sequences, SequencesExt, TLC, IOUtils, CBOR, SVG, Statistics
VARIABLE x
ASSUME SetToSeq({"zeta", "alpha", "mid"}) = <<"alpha", "zeta", "mid">>
Init == x = 0
Next == UNCHANGED x
====
