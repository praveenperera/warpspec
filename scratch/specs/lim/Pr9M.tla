---- MODULE Pr9M ----
EXTENDS Naturals, FiniteSets, Sequences
VARIABLE x
RECURSIVE D(_, _)
D(s, n) == IF n = 0 THEN s ELSE D(s \o s, n - 1)
Init == x = 0
Next == x' = IF Cardinality((1 .. 3000) \X (1 .. 3000)) > 0 THEN 0 ELSE 1
====
