---- MODULE SpecCall ----
\* TLC inlines a call of an operator with arguments in the SPECIFICATION and splits its body,
\* and splits a definition's body, so a FALSE conjunct inside either is found
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Id(p) == p
F == FALSE
P(n) == x = n
Spec == Id(Init /\ [][Next]_x /\ Id(FALSE))
SpecDef == Init /\ [][Next]_x /\ F
SpecState == P(1) /\ [][Next]_x
TypeOK == x \in 0..1
====
