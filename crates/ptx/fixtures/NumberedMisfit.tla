---- MODULE NumberedMisfit ----
\* each variable grows past the room the packed layout gives it in an action of its own, so a stop
\* leaves the number of the one whose value did not fit and of the limit it is past. z has two. GrowW
\* stores all of w, so the limit is found in an element of one entry
EXTENDS Integers, Sequences
VARIABLES x, y, z, w
Init == x = 0 /\ y = 0 /\ z = [n |-> 0, q |-> <<>>] /\ w = [i \in 1..2 |-> <<>>]
GrowX == x' = x + 300 /\ UNCHANGED <<y, z, w>>
GrowY == y' = y + 200 /\ UNCHANGED <<x, z, w>>
GrowN == z' = [z EXCEPT !.n = @ + 100] /\ UNCHANGED <<x, y, w>>
GrowQ == z' = [z EXCEPT !.q = Append(@, 7)] /\ UNCHANGED <<x, y, w>>
GrowW == /\ \E i \in 1..2 : w' = [w EXCEPT ![i] = Append(@, [a |-> 900 * Len(@), b |-> Len(@)])]
         /\ UNCHANGED <<x, y, z>>
Next == GrowX \/ GrowY \/ GrowN \/ GrowQ \/ GrowW
====
