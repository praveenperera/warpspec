---- MODULE s_EmptyValue ----
EXTENDS Naturals, SequencesExt
VARIABLE x
Op(a) == a
Init == x = <<>>
Next == x' = RemoveFirstMatch(x, Op)
====
