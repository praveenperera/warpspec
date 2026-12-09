---- MODULE CutFirst ----
\* From the initial state Grow's successor, pruned by Cap, has its 13th element cut short,
\* and Bad, tried after it, divides by zero. TLC checks the invariants on Grow's pruned
\* successor first and reports Safe there; the cut, met first, must widen rather than let
\* Bad's error stand, and the wider run, with Bad's error beside Safe, stops on it
EXTENDS Sequences, Naturals
VARIABLES s, x
Init == s = <<0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0>> /\ x = 0
Grow == s' = Append(s, 1) /\ UNCHANGED x
Bad == x' = 1 \div x /\ UNCHANGED s
Next == Grow \/ Bad
TypeOK == s \in Seq(Nat) /\ x \in Nat
Cap == Len(s) <= 12
Safe == Len(s) # 13
====
