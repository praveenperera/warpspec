---- MODULE SetToSeqSparse ----
EXTENDS Integers, Sequences, SequencesExt, FiniteSets
VARIABLE s
Init == s = {}
Next == s = {} /\ \E n \in 1 .. 3000 : s' = {<<"zeta", n>>, <<"alpha", n>>}
Inv == LET q == SetToSeq(s) IN Len(q) = 2 => q[1][1] = "zeta"
====
