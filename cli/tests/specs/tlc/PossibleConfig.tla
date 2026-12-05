---- MODULE PossibleConfig ----
\* _POSSIBLE predicates that read TLC's settings, which they see as the run has them
EXTENDS TLC
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Deadlock == x = 0 /\ TLCGet("config").deadlock
OneWorker == x = 0 /\ TLCGet("config").worker = 1
====
