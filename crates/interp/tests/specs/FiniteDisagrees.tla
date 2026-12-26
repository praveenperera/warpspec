---- MODULE FiniteDisagrees ----
EXTENDS Naturals, FiniteSets
VARIABLES x, s

Init == x = 0 /\ s = "a"
Next == x < 2 /\ x' = x + 1 /\ UNCHANGED s
\* TLC keeps the intersection of two SUBSETs lazy and answers IsFiniteSet without listing it,
\* so the invariant fails on the second state (exit 12); tier 0 keeps the intersection lazy too
Inv == x < 1 \/ ~IsFiniteSet((SUBSET {x}) \cap (SUBSET {s}))
====
