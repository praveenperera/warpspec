---- MODULE RegisterFan ----
\* One state sets a register and fans out to 1,024 successors, so a table that runs out of
\* room while that one state expands must still keep within the memory budget
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Fan == x = 0 /\ TLCSet(0, x) /\ x' \in 1..1024
Next == Fan \/ (x # 0 /\ UNCHANGED x)
TypeOK == x \in 0..1024
====
