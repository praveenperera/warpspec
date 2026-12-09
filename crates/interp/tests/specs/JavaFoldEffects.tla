---- MODULE JavaFoldEffects ----
\* TLC's Java folds call the operator once per element with values, whatever it reads, so
\* an operator that ignores the accumulator still runs at every element
EXTENDS Naturals, Sequences, TLC, FiniteSetsExt, SequencesExt
VARIABLE x
Log(v) == IF TLCSet(9, Append(TLCGet(9), v)) THEN v ELSE v
Init == x = 0
Next == UNCHANGED x
Inv ==
  /\ TLCSet(9, <<>>)
  /\ FoldLeft(LAMBDA a, b : Log(b), 0, <<5, 6, 7>>) = 7
  /\ TLCGet(9) = <<5, 6, 7>>
  /\ TLCSet(9, <<>>)
  /\ FoldRight(LAMBDA a, b : Log(a), <<5, 6, 7>>, 0) = 5
  /\ TLCGet(9) = <<7, 6, 5>>
  /\ TLCSet(9, <<>>)
  /\ FoldSet(LAMBDA a, b : Log(a), 0, {7, 5, 6}) = 7
  /\ TLCGet(9) = <<5, 6, 7>>
====
