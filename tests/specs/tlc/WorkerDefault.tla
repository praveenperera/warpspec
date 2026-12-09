---- MODULE WorkerDefault ----
\* without -workers TLC runs one worker, whatever threads warpspec runs, so P is never
\* witnessed
EXTENDS TLC, Naturals
VARIABLE x
Init == x = 0
Next == UNCHANGED x
P == x = 0 /\ TLCGet("config").worker > 1
====
