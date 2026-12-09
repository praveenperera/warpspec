---- MODULE WideFallback ----
EXTENDS Naturals, Sequences
VARIABLE s
TypeOK == s \in Seq(Nat) /\ Len(s) <= 180
Init == s = <<1>>
Next == s' = Tail(s \o s)
====
