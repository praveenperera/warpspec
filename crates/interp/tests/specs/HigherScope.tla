---- MODULE HigherScope ----
EXTENDS Naturals, HigherScopeHelper
VARIABLE x
F(v) == v = 0
Init == x = 0
Next == x' = 1
Safe == Apply(F, x)
====
