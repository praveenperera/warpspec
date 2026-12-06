---- MODULE SpecParts ----
\* SPECIFICATIONs TLC splits into Init, Next and fairness without a top-level [][Next]_v
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Sane == 1 > 2
InitOnly == Init
LetBoxed == LET N == Next IN Init /\ [][N]_x
FalseConjunct == Init /\ [][Next]_x /\ Sane
VarSpec == Init /\ x
Small == x < 2
Flips == <>(x = 1)
Starts == x = 0
====
