---- MODULE FunSetDomainOverflow ----
EXTENDS Integers, FiniteSets
VARIABLE x

Init == x = 0
Next == UNCHANGED x
\* TLC asks the domain its size before the range, and 0..2147483647 has more members than
\* its 32-bit size holds, although the set has one member
Inv == x = 0 /\ Cardinality([0..2147483647 -> {0}]) = 1
====
