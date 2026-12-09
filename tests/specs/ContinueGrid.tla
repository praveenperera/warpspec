---- MODULE ContinueGrid ----
\* Two invariants fail at different depths, and the states that fail go on to more states,
\* so a search that continues past violations reaches all 20 states
EXTENDS Naturals

VARIABLES x, y

TypeOK == x \in 0..4 /\ y \in 0..3

Init == x = 0 /\ y = 0

Next == \/ x < 4 /\ x' = x + 1 /\ UNCHANGED y
        \/ y < 3 /\ y' = y + 1 /\ UNCHANGED x

\* fails in the 4 states with x = 2, first at depth 3
NotXTwo == x # 2

\* fails in (3, 3), (4, 2) and (4, 3); (2, 4) cannot occur, and a state failing both
\* invariants reports only NotXTwo, the first in the cfg
SumBelowSix == x + y < 6

\* both as one PROPERTY of two clauses, which fails in all 7 of those states
Both == [](x # 2) /\ [](x + y < 6)
====
