---- MODULE EncodingOverflow ----
\* x has no TypeOK bound, but Next's guard proves that it ends at 40, which five bits do not
\* hold: a compiled search gives it six. TLC: 41 distinct states
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 40 /\ x' = x + 1
====
