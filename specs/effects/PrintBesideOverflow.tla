---- MODULE PrintBesideOverflow ----
\* A sequence outgrows its first capacity after several printed steps
EXTENDS Naturals, Sequences, TLC
VARIABLE q
Init == q = <<>>
Next == Len(q) < 24 /\ PrintT(<<"len", Len(q)>>) /\ q' = Append(q, Len(q) % 3)
Inv == Len(q) < 30
====
