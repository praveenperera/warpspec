---- MODULE IntervalTuple ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = <<1..2, [a |-> 2..3]>>
Next == UNCHANGED x
Inv == ToString(x) = "<<{1, 2}, [a |-> {2, 3}]>>"
====
