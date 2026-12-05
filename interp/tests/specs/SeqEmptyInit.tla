---- MODULE SeqEmptyInit ----
EXTENDS Sequences
VARIABLE x
Init == x \in Seq({})
Next == UNCHANGED x
====
