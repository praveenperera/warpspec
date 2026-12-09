---- MODULE ArgOrderSubSeq ----

EXTENDS Integers, Sequences, TLC, FiniteSets
VARIABLE x
Init == x = 0
Next == x' = x /\ (SubSeq(<<1>>, TRUE, Assert(FALSE,"rhs")) = <<1>>)
====
