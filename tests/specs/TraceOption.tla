---- MODULE TraceOption ----
EXTENDS Naturals, Sequences
VARIABLE s
Init == s = <<>>
Next == Len(s) < 40 /\ s' = Append(s, 1)
TypeOK == s \in Seq(Nat)
====
