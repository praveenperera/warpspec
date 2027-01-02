---- MODULE PrintBeforeAtomError ----
\* Next prints, and a temporal PROPERTY raises on a later state
EXTENDS Naturals, Sequences, TLC
VARIABLE x
Init == x = 0
Next == PrintT(<<"from", x>>) /\ x' = IF x = 4 THEN 0 ELSE x + 1
Reaches == [](x # 3 \/ Assert(FALSE, "atom"))
====
