---- MODULE WidenBudget ----
\* An integer and a sequence that both outgrow --int-bits 1 and --seq-words 1, so the check
\* widens each flag to its limit one doubling at a time; TLC finds 12341 distinct states
EXTENDS Sequences, Naturals
VARIABLES s, x
Init == s = <<>> /\ x = 0
Grow == Len(s) < 40 /\ s' = Append(s, 1023) /\ UNCHANGED x
Count == x < 300 /\ x' = x + 1 /\ UNCHANGED s
Next == Grow \/ Count
TypeOK == s \in Seq(0..1023) /\ x \in Nat
====
