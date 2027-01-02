---- MODULE A5 ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLE x
Init == x = <<1..5000, 1>>
Next == \E j \in 1..3 : x' = <<x[1] \ {j}, 1 - x[2]>>
Inv == 5000 \in x[1]
====
