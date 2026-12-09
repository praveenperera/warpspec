---- MODULE HigherScopeOwn ----
EXTENDS Naturals, HigherScopeHelper
VARIABLE x
F(v) == v = 0
Init == x = 0
Next == x' = 1
Safe == Helper(x) /\ x \in {0, 1}
Bad == ~Helper(x)
====
