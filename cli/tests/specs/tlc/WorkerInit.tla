---- MODULE WorkerInit ----
\* Init reads TLC's workers, which the _POSSIBLE count after the run reads too: x = 2 under
\* -workers 2, so P is never witnessed
EXTENDS TLC
VARIABLE x
Init == x = TLCGet("config").worker
Next == UNCHANGED x
P == x = 1
====
