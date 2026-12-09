---- MODULE DropAppendFull ----
EXTENDS Sequences, Naturals
VARIABLES s, x
Init == (s = <<>> \/ s = [i \in 1..28 |-> IF i = 1 THEN 0 ELSE 1023]) /\ x = 0
Grow == Len(s) = 28 /\ x = 0 /\ x' = Len(Append(s, 1)) /\ UNCHANGED s
Loop == Len(s) = 0 /\ UNCHANGED <<s, x>>
Next == Grow \/ Loop
Cap == Len(s) <= 28
====
