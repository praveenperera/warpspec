---- MODULE ArgOrderAppend ----

EXTENDS Integers, Sequences, TLC, FiniteSets
VARIABLE x
Init == x = 0
Next == x' = x /\ (Append(TRUE, Assert(FALSE,"rhs")) = <<1>>)
====
