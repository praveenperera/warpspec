---- MODULE PrunedTruncatedWide ----
\* PrunedTruncated with elements TypeOK bounds to 10 bits, whose 12 fill the words Cap's cap
\* gives the sequence whatever --int-bits is, so only --seq-cap-room makes room for the 13th
EXTENDS Sequences, Naturals
VARIABLE s
Init == s = <<0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0>>
Grow == s' = Append(s, 1023)
Next == Grow
TypeOK == s \in Seq(0..1023)
Cap == Len(s) <= 12
====
