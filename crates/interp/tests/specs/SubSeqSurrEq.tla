---- MODULE SubSeqSurrEq ----
EXTENDS Naturals, Sequences
VARIABLE x
Init == x = 0
Next == x' = 1
Inv == x = 0 \/ SubSeq("😀", 1, 1) = SubSeq("😀", 2, 2)
====
