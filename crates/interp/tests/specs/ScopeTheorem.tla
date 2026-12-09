---- MODULE ScopeTheorem ----
EXTENDS Naturals, TLC
VARIABLE x
THEOREM Shown == PrintT("theorem") /\ \A S : S = S
Plain == PrintT("plain")
Init == x = 0
Next == x' = x
====
