---- MODULE JavaSelectStops ----
\* TLC's Java SelectInSeq and its kin stop at the first element the test holds of, so a
\* later element the test cannot evaluate is never tested, where the definitions test all
EXTENDS Naturals, Sequences, FiniteSetsExt, SequencesExt
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv ==
  /\ SelectInSeq(<<[f |-> 1], [f |-> 2], [g |-> 3]>>, LAMBDA e : e.f = 2) = 2
  /\ SelectLastInSeq(<<[g |-> 3], [f |-> 2], [f |-> 1]>>, LAMBDA e : e.f = 2) = 2
  /\ SelectInSubSeq(<<[g |-> 3], [f |-> 2], [g |-> 3]>>, 2, 3, LAMBDA e : e.f = 2) = 2
  /\ SelectLastInSubSeq(<<[g |-> 3], [f |-> 2], [f |-> 2]>>, 1, 3, LAMBDA e : e.f = 2) = 3
  /\ RemoveFirstMatch(<<[f |-> 1], [f |-> 2], [g |-> 3]>>, LAMBDA e : e.f = 2)
       = <<[f |-> 1], [g |-> 3]>>
  /\ Quantify({3, 1, 2}, LAMBDA e : e > 1) = 2
====
