---- MODULE LiveFrontier ----
\* The initial-state property P fails before the invariant does, which a safety search that
\* fills its frontier at depth 1 would report first
EXTENDS Naturals

VARIABLE x

Init == x = 0

\* two initial states, more than a one-state frontier holds
Init2 == x \in {0, 1}

Next == x' \in {1, 2}

Inv == x < 2

P == x = 1
====
