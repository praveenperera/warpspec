---- MODULE Keys ----
EXTENDS Naturals
CONSTANT Arity
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Lookup == IF Arity = 2
          THEN [i, j \in 0..1 |-> i + j][<<x, x>>] = 2 * x
          ELSE [i, j, k \in 0..1 |-> i + j + k][<<x, x, x>>] = 3 * x
====
