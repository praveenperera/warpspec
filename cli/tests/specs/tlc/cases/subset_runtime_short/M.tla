---- MODULE M ----
EXTENDS Naturals
CONSTANTS m, t
VARIABLE s
Init == s = {m, t}
Next == s' \in {{m}, {t}, {m,t}}
Inv == ~(s \subseteq 1..2)
====
