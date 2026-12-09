---- MODULE Shortcut ----
\* Two ways to x = 3: Walk counts up one at a time and Jump goes straight there. Walk comes first
\* in Next, so a depth-first search reaches 3 the long way first, three steps deep, though Leave
\* takes it on to 10, which Safe forbids, two steps from Init
EXTENDS Naturals

VARIABLE x

Init == x = 0

Walk == x < 3 /\ x' = x + 1
Jump == x = 0 /\ x' = 3
Leave == x = 3 /\ x' = 10

Next == Walk \/ Jump \/ Leave

Safe == x /= 10
====
