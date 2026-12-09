---- MODULE AnyPrints ----
EXTENDS Integers, Sequences, SequencesExt, TLC, IOUtils, CBOR, SVG, Statistics
VARIABLE x
ASSUME ToString(Any) = "Any"
Init == x = 0
Next == UNCHANGED x
====
