---- MODULE NumberedMisfit ----
\* each variable grows past the room the packed layout gives it in an action of its own, so a stop
\* leaves the number of the one whose value did not fit and of the limit it is past. z has two
EXTENDS Integers, Sequences
VARIABLES x, y, z
Init == x = 0 /\ y = 0 /\ z = [n |-> 0, q |-> <<>>]
GrowX == x' = x + 300 /\ UNCHANGED <<y, z>>
GrowY == y' = y + 200 /\ UNCHANGED <<x, z>>
GrowN == z' = [z EXCEPT !.n = @ + 100] /\ UNCHANGED <<x, y>>
GrowQ == z' = [z EXCEPT !.q = Append(@, 7)] /\ UNCHANGED <<x, y>>
Next == GrowX \/ GrowY \/ GrowN \/ GrowQ
====
