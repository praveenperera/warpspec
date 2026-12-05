---- MODULE TailSurrogate ----
EXTENDS Naturals, Sequences
VARIABLE x
Init == x = 0
Next == x' = 1
Inv == x = 0 \/ Tail("😀") = ""
====
