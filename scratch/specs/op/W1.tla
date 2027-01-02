---- MODULE W1 ----
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANT P
VARIABLE x
Init == x = <<{}, 0>>
Next == x[2] < 9 /\ x' = <<1..(Cardinality(x[1]) * 2 + 1), x[2] + 1>>
Inv == Cardinality(x[1]) < 600
====
