---- MODULE PastRoom ----
\* A sequence no fact bounds whose 32-bit elements outgrow the 16 words a widening reaches
\* before Inv fails: the compiled check widens its sequences to 4, 8 and 16 words, then stops
\* on the overflow, while TLC reaches the violation at n = 40.
\* TLC: Inv violated after 41 states, 41 generated and 41 distinct
EXTENDS Naturals, Sequences
VARIABLES n, s
Init == n = 0 /\ s = <<>>
Next == n < 60 /\ n' = n + 1 /\ s' = Append(s, (n % 2) * 2147483647)
Inv == n # 40
====
