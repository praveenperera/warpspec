---- MODULE PrunedBuiltin ----
EXTENDS Naturals, SequencesExt
VARIABLE x
Init == x = 0
Next == x' \in 1..2
Keep == x = 0
Inv == IF x = 1 THEN Contains(<<x>>, x) ELSE TRUE
====
