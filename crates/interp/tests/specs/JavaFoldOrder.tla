---- MODULE JavaFoldOrder ----
\* TLC overrides these folds with Java methods that loop over the set, the domain or the
\* sequence, and not with their definitions through MapThenFoldSet, whose order differs for
\* an operator that does not commute
EXTENDS Naturals, Sequences, TLC, Folds, FiniteSetsExt, Functions, SequencesExt
VARIABLE x
Cat(a, b) == <<a>> \o b
Init == x = 0
Next == UNCHANGED x
Inv ==
  /\ FoldSet(Cat, <<>>, {1, 2, 3}) = <<3, 2, 1>>
  /\ MapThenFoldSet(Cat, <<>>, LAMBDA e : e, LAMBDA s : CHOOSE e \in s : TRUE, {1, 2, 3})
       = <<1, 2, 3>>
  /\ FoldFunction(Cat, <<>>, [i \in {1, 2, 3} |-> 10 * i]) = <<30, 20, 10>>
  /\ FoldFunctionOnSet(Cat, <<>>, [i \in {1, 2, 3} |-> 10 * i], {1, 3}) = <<30, 10>>
  /\ FoldSeq(Cat, <<>>, <<5, 6, 7>>) = <<7, 6, 5>>
  /\ FoldLeft(LAMBDA a, b : a \o <<b>>, <<>>, <<5, 6, 7>>) = <<5, 6, 7>>
  /\ FoldRight(Cat, <<5, 6, 7>>, <<>>) = <<5, 6, 7>>
  /\ FoldLeftDomain(LAMBDA a, b : a \o <<b>>, <<>>, <<5, 6, 7>>) = <<1, 2, 3>>
  /\ FoldRightDomain(Cat, <<5, 6, 7>>, <<>>) = <<1, 2, 3>>
====
