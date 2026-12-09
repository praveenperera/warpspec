---- MODULE ConcatToOther ----
EXTENDS Sequences, Naturals
VARIABLES s, t
Init == (s = [i \in 1..25 |-> 900] /\ t = <<>>) \/ (s = <<>> /\ t = [i \in 1..27 |-> 900])
Grow == Len(s) = 25 /\ Len(t) = 0 /\ t' = s \o <<6>> /\ UNCHANGED s
Loop == Len(s) = 0 /\ UNCHANGED <<s, t>>
Next == Grow \/ Loop
Cap == Len(s) <= 25 /\ Len(t) <= 30
====
