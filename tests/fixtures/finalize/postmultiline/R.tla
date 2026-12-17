---- MODULE R ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Inv == x < 2
Post == TLCGet("distinct") = 3 /\ PrintT([a |-> 1..20, b |-> 1..20, c |-> "a long string that pushes the record past eighty columns"])
====
