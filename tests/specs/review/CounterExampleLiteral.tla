---- MODULE CounterExampleLiteral ----
EXTENDS Integers, Sequences, SequencesExt, TLC, IOUtils, CBOR, SVG, Statistics
VARIABLE x
ASSUME ToString([state |-> 1, action |-> 2]) = "[action |-> 2, state |-> 1]"
Init == x = 0
Next == UNCHANGED x
====
