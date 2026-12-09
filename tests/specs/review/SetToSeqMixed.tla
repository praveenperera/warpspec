---- MODULE SetToSeqMixed ----
EXTENDS Integers, Sequences, SequencesExt, TLC, IOUtils, CBOR, SVG, Statistics
VARIABLE x
ASSUME SetToSeq({1, "a"}) # <<>>
Init == x = 0
Next == UNCHANGED x
====
