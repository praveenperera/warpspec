---- MODULE NumberedMisfit ----
\* x and y each grow in an action of their own past the room the packed layout gives them, so a
\* stop leaves the number of the variable whose value did not fit
EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\ y = 0
GrowX == x' = x + 300 /\ UNCHANGED y
GrowY == y' = y + 200 /\ UNCHANGED x
Next == GrowX \/ GrowY
====
