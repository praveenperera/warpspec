---- MODULE s_RemoveTrue ----
EXTENDS Naturals, SequencesExt
VARIABLE x
Op(a) == TRUE
Init == x = <<0>>
Next == x' = RemoveFirstMatch(x, Op)
====
