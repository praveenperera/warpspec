---- MODULE RejectedTrace ----
EXTENDS Naturals
VARIABLE x

Init == x = 0
Next == x < 2 /\ x' = x + 1
Inv == x \notin {1, TRUE}
Bad == x < 2
====
