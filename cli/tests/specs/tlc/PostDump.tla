---- MODULE PostDump ----
\* a counterexample, which TLC dumps as a POSTCONDITION among the command line's
EXTENDS PostDefs, Naturals
VARIABLE x
Init == x = 0
Next == x' = x + 1
Inv == x < 1
====
