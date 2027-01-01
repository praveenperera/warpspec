---- MODULE BlockingQueueFair ----
EXTENDS Naturals, Sequences, Functions
VARIABLES buffer, a, b
vars == <<buffer, a, b>>
Waiting == Range(a) \cup Range(b)
Init == buffer = <<>> /\ a = <<>> /\ b = <<>>
Notify(s) == IF s = <<>> THEN UNCHANGED s ELSE s' = Tail(s)
Wait(t,s) == s' = Append(s,t) /\ UNCHANGED buffer
Put(p) == /\ p \notin Range(a)
          /\ IF Len(buffer) < 2 THEN buffer' = Append(buffer,p) /\ Notify(b) /\ UNCHANGED a
             ELSE Wait(p,a) /\ UNCHANGED b
Get(c) == /\ c \notin Range(b)
          /\ IF buffer = <<>> THEN Wait(c,b) /\ UNCHANGED a
             ELSE buffer' = Tail(buffer) /\ Notify(a) /\ UNCHANGED b
Next == (\E p \in 1..4 : Put(p)) \/ (\E c \in 5..6 : Get(c))
Spec == Init /\ [][Next]_vars /\ (\A p \in 1..4 : WF_vars(Put(p))) /\ (\A c \in 5..6 : WF_vars(Get(c)))
Wake(S) == IF Waiting \cap S = {} THEN UNCHANGED Waiting
           ELSE \E t \in Waiting \cap S : Waiting' = Waiting \ {t}
Step(p) == /\ p \notin Waiting
           /\ IF Len(buffer) < 2 THEN buffer' = Append(buffer,p) /\ Wake(5..6)
              ELSE Waiting' = Waiting \cup {p} /\ UNCHANGED buffer
Progress == \A p \in 1..4 : []<>(<<Step(p)>>_<<buffer,Waiting>>)
====
