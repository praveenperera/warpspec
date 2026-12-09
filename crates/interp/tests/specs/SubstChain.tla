---- MODULE SubstChain ----
\* a cfg replacement whose replacement is itself replaced
CONSTANTS A, B
VARIABLE x
C == 1
Init == x = A
Next == x' = x
====
