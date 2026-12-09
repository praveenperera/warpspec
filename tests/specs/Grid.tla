---- MODULE Grid ----
\* Three counters climbing to 110, 110 and 15, past the generator's default 5-bit integers
\* but within 8 signed bits. Levels reach 1,712 states, wider than one CPU work chunk,
\* so several threads insert into the visited set at once
EXTENDS Integers
VARIABLES x, y, z
Init == x = 0 /\ y = 0 /\ z = 0
IncX == x < 110 /\ x' = x + 1 /\ UNCHANGED <<y, z>>
IncY == y < 110 /\ y' = y + 1 /\ UNCHANGED <<x, z>>
IncZ == z < 15 /\ z' = z + 1 /\ UNCHANGED <<x, y>>
Fold == x > y /\ x' = y /\ y' = x /\ UNCHANGED z
Done == x = 110 /\ y = 110 /\ z = 15 /\ UNCHANGED <<x, y, z>>
Next == IncX \/ IncY \/ IncZ \/ Fold \/ Done
====
