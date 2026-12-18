---- MODULE ScopedArity ----
EXTENDS ScopedArityBase, Naturals
VARIABLE x
G == 9
H(t) == 7
Init == x = 0
Next == UNCHANGED x
Inv == TRUE
====
