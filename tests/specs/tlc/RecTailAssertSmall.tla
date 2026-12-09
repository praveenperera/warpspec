---- MODULE RecTailAssertSmall ----
EXTENDS Naturals, TLC
Nodes == 1..2
RECURSIVE Root(_, _)
Root(p, n) == IF Assert(p[n] # n + 1, "root check") /\ p[n] = n THEN n ELSE Root(p, p[n])
RECURSIVE Depth(_, _, _)
Depth(p, n, d) == IF p[n] = n THEN d ELSE Depth(p, p[n], d + 1)
VARIABLE parent
Init == parent = [n \in Nodes |-> n]
Link(a, b) == /\ parent[a] = a /\ Root(parent, b) # a /\ parent' = [parent EXCEPT ![a] = b]
Next == \E a, b \in Nodes : Link(a, b)
Inv == \A n \in Nodes : parent[Root(parent, n)] = Root(parent, n) /\ Depth(parent, n, 0) < 5
====
