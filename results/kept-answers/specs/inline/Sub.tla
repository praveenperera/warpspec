---- MODULE Sub ----
EXTENDS TLC, Integers, FiniteSets, Functions
CONSTANT P
Norm == Cardinality({P, (10 :> FALSE @@ 20 :> 1 @@ 30 :> 1)}) = 2
Check == ~IsInjective(P)
Sort == Cardinality(P) = 2
Absent == [a |-> 1] \notin P
====
