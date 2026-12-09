---- MODULE UnchangedOrder ----
\* UNCHANGED evaluates its tuple in order, so x + y needs x' and y' before they are set
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == UNCHANGED <<x + y, x, y>>
====
