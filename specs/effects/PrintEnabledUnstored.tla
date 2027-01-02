---- MODULE PrintEnabledUnstored ----
\* ENABLED of a state the search has not stored: one Init still builds, and a successor a
\* constraint judges
EXTENDS Naturals, TLC
VARIABLES x, y

Init == x \in {0, 1} /\ PrintT(<<"init", x, ENABLED (x = 0 /\ x' = 1)>>) /\ y = 0

Next == x < 3 /\ x' = x + 1 /\ y' = y

Judge == PrintT(<<"judge", x, ENABLED (x < 2 /\ x' = x)>>)
====
