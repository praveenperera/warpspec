---- MODULE PostNamedRead ----
\* a constant definition that reads a register fails as TLC computes it at startup, so TLC
\* computes it at its use, where its named write lands; one that only writes does not
EXTENDS Naturals, TLC
VARIABLE x
Dropped == TLCSet("s:d", 3)
Write == TLCSet("s:w", TLCGet("s:o"))
Late == TLCSet("s:l", 4) /\ TLCGet("s:o") = 1
Nested == Dropped /\ TLCSet("s:n", TLCGet("s:o") + 1)
ASSUME TLCSet("s:o", 1)
ASSUME Write
ASSUME Late
ASSUME Nested
ASSUME Dropped
Init == x = 0
Next == UNCHANGED x
Show == PrintT(TLCGet("all:named"))
====
