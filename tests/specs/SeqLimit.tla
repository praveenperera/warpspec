---- MODULE SeqLimit ----
\* 101 10-bit elements fill the widest carrier, so Tail(Append(s, 1023)) passes through a
\* sequence no layout packs; pruning it under the CONSTRAINT would lose the state TLC
\* breaks Safe in, so the run stops
EXTENDS Naturals, Sequences
VARIABLE s
Init == s = [i \in 1..101 |-> 0]
Next == s' = Tail(Append(s, 1023))
TypeOK == s \in Seq(0..1023)
Safe == s[101] = 0
Cap == Len(s) <= 101
====
