---- MODULE AliasLasso ----
\* A liveness counterexample printed through an ALIAS: the cycle's last state steps back to its
\* first for the primed field, as TLC evaluates it (results/tlc/regress/alias_lasso-w1.log)
EXTENDS Naturals
VARIABLES x, hidden

Init == x = 0 /\ hidden = 0
Next == x' = (x + 1) % 3 /\ hidden' = hidden
Spec == Init /\ [][Next]_<<x, hidden>> /\ WF_<<x, hidden>>(Next)
Reaches == <>(x = 5)
Alias == [now |-> x, then |-> x']
====
