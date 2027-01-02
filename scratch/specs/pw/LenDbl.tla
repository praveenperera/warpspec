---- MODULE LenDbl ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
RECURSIVE D(_, _)
D(s, n) == IF n = 0 THEN s ELSE D(s \o s, n - 1)
Init == x = 0
Next == x' = (x + 1) % 3
Inv == Len(D(<<1>>, 13)) > x
====
