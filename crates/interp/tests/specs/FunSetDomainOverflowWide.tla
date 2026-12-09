---- MODULE FunSetDomainOverflowWide ----
EXTENDS Integers, FiniteSets
VARIABLE x

Init == x = 0
Next == UNCHANGED x
Inv == x = 0 /\ Cardinality([(-2147483647-1)..2147483647 -> {0}]) = 1
====
