---- MODULE R ----
EXTENDS TLC, Naturals
VARIABLE x
Init == x = 0
Next == x' = x + 1
Inv == x < 1
A == IF PrintT(<<"alias", x>>) THEN [x |-> x] ELSE [x |-> x]
Post == PrintT([a |-> 1..20, b |-> 1..20, c |-> "a long string to force wrapping of the value"])
====
