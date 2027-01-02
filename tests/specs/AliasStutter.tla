---- MODULE AliasStutter ----
\* A liveness counterexample that stutters on its last state, printed through an ALIAS
EXTENDS Naturals
VARIABLES x, hidden

Init == x = 0 /\ hidden = 0
Next == x < 1 /\ x' = x + 1 /\ hidden' = hidden
Spec == Init /\ [][Next]_<<x, hidden>>
Reaches == <>(x = 5)
Alias == [now |-> x, then |-> x']
====
