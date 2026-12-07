---- MODULE FaultBetween ----
\* Next keeps x = 1, builds x = 2 for the CONSTRAINT to prune, then fails, before the x = 3
\* it would build next: TLC counts the pruned successor before the error and not the one after
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Built == x' \in {1, 2}
Fails == x = 0 /\ Assert(FALSE, "next failed") /\ x' = x
Later == x' = 3
Next == Built \/ Fails \/ Later
Keep == x < 2
Witness == x' = x
====
