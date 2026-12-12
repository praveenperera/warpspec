---- MODULE AliasContinue ----
\* A bounded search that -continue checks to the end past the state that fails Small, its
\* trace printed through an ALIAS that hides secret
EXTENDS Naturals
VARIABLES x, secret
Init == x = 0 /\ secret = 7
Next == x < 3 /\ x' = x + 1 /\ UNCHANGED secret
Small == x < 3
Shown == [total |-> x, next |-> x']
====
