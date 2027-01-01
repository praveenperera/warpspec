---- MODULE BlockingQueueSplit ----
EXTENDS Naturals, Sequences
VARIABLES buffer, a, b
Init == buffer = <<>> /\ a = {} /\ b = {}
Notify(s) == IF s = {} THEN UNCHANGED s ELSE \E t \in s : s' = s \ {t}
Wait(t,s) == s' = s \cup {t} /\ UNCHANGED buffer
Put(p) == /\ p \notin a
          /\ IF Len(buffer) < 2 THEN buffer' = Append(buffer,p) /\ Notify(b) /\ UNCHANGED a
             ELSE Wait(p,a) /\ UNCHANGED b
Get(c) == /\ c \notin b
          /\ IF buffer = <<>> THEN Wait(c,b) /\ UNCHANGED a
             ELSE buffer' = Tail(buffer) /\ Notify(a) /\ UNCHANGED b
Next == (\E p \in 1..2 : Put(p)) \/ Get(3)
Safe == buffer \in Seq(1..2) /\ a \in SUBSET (1..2) /\ b \in SUBSET {3}
====
