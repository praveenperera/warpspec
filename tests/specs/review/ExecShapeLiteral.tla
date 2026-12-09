---- MODULE ExecShapeLiteral ----
EXTENDS Integers, Sequences, SequencesExt, TLC, IOUtils, CBOR, SVG, Statistics
VARIABLE x
ASSUME ToString([stderr |-> "", exitValue |-> 0, stdout |-> ""]) = "[exitValue |-> 0, stdout |-> \"\", stderr |-> \"\"]"
Init == x = 0
Next == UNCHANGED x
====
