---- MODULE ParseError ----
\* SANY's parser rejects the unfinished Next: TLC exits 150
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x +
====
