---- MODULE ExecShapeBuilt ----
EXTENDS Integers, Sequences, SequencesExt, TLC, IOUtils, CBOR, SVG, Statistics
VARIABLE x
ASSUME ToString(IOExec(<<"true">>)) = "[exitValue |-> 0, stdout |-> \"\", stderr |-> \"\"]"
ASSUME ToString([stderr |-> "", exitValue |-> 1, stdout |-> ""]) = "[stderr |-> \"\", exitValue |-> 1, stdout |-> \"\"]"
Init == x = 0
Next == UNCHANGED x
====
