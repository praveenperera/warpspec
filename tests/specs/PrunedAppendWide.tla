---- MODULE PrunedAppendWide ----
\* s sits at the cap Cap gives it, with its 25 10-bit elements filling its carrier, and
\* Grow stores Append(s, 6) into t, which Cap lets hold 30. TLC keeps that successor and
\* deadlocks there (3 distinct states, 4 generated): s's cap must not prune a value t holds
EXTENDS Naturals, Sequences
VARIABLES s, t
Init == (s = [i \in 1..25 |-> 900] /\ t = <<>>) \/ (s = <<>> /\ t = [i \in 1..27 |-> 900])
Grow == Len(s) = 25 /\ Len(t) = 0 /\ t' = Append(s, 6) /\ UNCHANGED s
Loop == Len(s) = 0 /\ UNCHANGED <<s, t>>
Next == Grow \/ Loop
Cap == Len(s) <= 25 /\ Len(t) <= 30
====
