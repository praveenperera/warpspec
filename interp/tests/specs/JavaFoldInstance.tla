---- MODULE JavaFoldInstance ----
\* TLC runs a Java fold through an INSTANCE of its module too
EXTENDS Naturals, Sequences
VARIABLE x
F == INSTANCE FiniteSetsExt
G == INSTANCE Functions
Cat(a, b) == <<a>> \o b
Init == x = 0
Next == UNCHANGED x
Inv ==
  /\ F!FoldSet(Cat, <<>>, {1, 2, 3}) = <<3, 2, 1>>
  /\ G!FoldFunction(Cat, <<>>, <<4, 5, 6>>) = <<6, 5, 4>>
====
