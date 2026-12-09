---- MODULE SeqAppendTail ----
\* issue #26: Append at the cap of a sequence filling two words, trimmed back by Tail in
\* the same step, keeps the successor; TLC breaks Safe in the 13th state
EXTENDS Naturals, Sequences
VARIABLE s
Init == s = <<0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0>>
Next == s' = Tail(Append(s, 1023))
TypeOK == s \in Seq(0..1023)
Cap == Len(s) <= 12
Safe == s[1] = 0
====
