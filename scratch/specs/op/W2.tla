---- MODULE W2 ----
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANT P
VARIABLE x
Init == x = [a |-> {}, b |-> 0]
Next == x.b < 9 /\ x' = [x EXCEPT !.a = 1..(Cardinality(@) * 2 + 1), !.b = @ + 1]
Inv == Cardinality(x.a) < 600
====
