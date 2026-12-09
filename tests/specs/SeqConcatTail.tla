---- MODULE SeqConcatTail ----
\* eighteen 10-bit elements fill three words, and Tail(s \o <<1023>>) passes through
\* nineteen, which take four; TLC breaks Safe in the second state
EXTENDS Naturals, Sequences
VARIABLE s
Init == s = [i \in 1..18 |-> 0]
Next == s' = Tail(s \o <<1023>>)
TypeOK == s \in Seq(0..1023)
Bound == Len(s) <= 18
Safe == s[18] = 0
====
