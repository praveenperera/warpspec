---- MODULE AssumeUnevaluable ----
EXTENDS Naturals
VARIABLE x
ASSUME \A n \in Nat : n >= 0
Init == x = 0
Next == x' = 1 - x
====
