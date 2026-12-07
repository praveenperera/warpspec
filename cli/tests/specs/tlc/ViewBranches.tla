---- MODULE ViewBranches ----
\* -view prints each element of a VIEW's tuple as the branch TLC evaluated builds it
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x + 1
Inv == x < 2
ByIf == IF x = 0 THEN <<[z |-> 0, a |-> x]>> ELSE <<[z |-> 1, a |-> x]>>
ByCase == CASE x = 0 -> <<[z |-> 0, a |-> x]>> [] OTHER -> <<[y |-> x, b |-> 1]>>
Wrap(r) == LET s == [z |-> r, a |-> x] IN IF r > 0 THEN <<s>> ELSE <<[q |-> r, c |-> s]>>
ByLet == Wrap(x)
====
