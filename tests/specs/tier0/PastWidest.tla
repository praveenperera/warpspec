---- MODULE PastWidest ----
\* A sequence with no length bound whose 10-bit elements outgrow the widest carrier a
\* widening reaches (16 words) before Inv fails: the compiled check widens --seq-words to 4,
\* 8 and 16, then stops on the overflow, while TLC reaches the violation at Len(s) = 110.
\* TLC: Inv violated after 111 states, 111 generated and 111 distinct
EXTENDS Naturals, Sequences
VARIABLE s
Init == s = <<>>
Next == s' = Append(s, (Len(s) * 7) % 1000)
Inv == Len(s) # 110
====
