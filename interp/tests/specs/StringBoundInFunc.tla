---- MODULE StringBoundInFunc ----
EXTENDS Integers, Sequences, TLC, FiniteSets
VARIABLE x

Init == x = 0
Next == UNCHANGED x
Inv == IF x = 0 THEN ((CHOOSE s \in {"bb", "aa"} : TRUE) = "aa") ELSE TRUE
====
