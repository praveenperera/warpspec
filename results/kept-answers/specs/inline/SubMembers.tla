---- MODULE SubMembers ----
EXTENDS TLC, Integers, FiniteSets, Functions
VARIABLE x
S == INSTANCE Sub WITH P <- {<<x, 2>>, <<2, 3>>}
Init == x = 1
Next == S!Sort /\ S!Absent /\ UNCHANGED x
====
