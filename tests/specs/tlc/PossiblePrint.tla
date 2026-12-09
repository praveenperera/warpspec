---- MODULE PossiblePrint ----
EXTENDS TLC, Integers
VARIABLE x
Init == x = 0
Next == x' = 1 - x
PrintWitnessed == PrintT(x)
Never == x = 2
====
