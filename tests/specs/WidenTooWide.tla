---- MODULE WidenTooWide ----
\* t outgrows its default room; s, unbounded in its elements, packs 150 of them only while
\* integers keep their default width, so a widening of both flags does not generate and
\* the sequences alone widen. TLC: 14 states
EXTENDS Naturals, Sequences
VARIABLES s, t
Init == s = <<>> /\ t = <<>>
Next == Len(t) < 13 /\ t' = Append(t, 1023) /\ UNCHANGED s
TypeOK == s \in Seq(Nat) /\ t \in Seq(0..1023)
Bound == Len(s) <= 150
====
