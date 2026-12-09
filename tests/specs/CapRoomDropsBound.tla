---- MODULE CapRoomDropsBound ----
EXTENDS Sequences, Naturals
VARIABLES s, t
Init == (s = [i \in 1..25 |-> 900] /\ t = <<>>) \/ (s = <<>> /\ t = [i \in 1..27 |-> 900])
Grow == Len(s) = 25 /\ Len(t) = 0 /\ s' = Append(s, 6) /\ UNCHANGED t
Loop == Len(s) = 0 /\ UNCHANGED <<s, t>>
Next == Grow \/ Loop
Cap == Len(s) <= 25 /\ Len(t) <= 30
Safe == Len(s) # 26
====
