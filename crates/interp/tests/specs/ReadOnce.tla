---- MODULE ReadOnce ----
\* Operator arguments read once, twice, inside a quantifier and through a LET, each a print
\* whose count shows how often the argument is evaluated
EXTENDS Naturals, TLC
VARIABLE x
Once(a) == a
Twice(a) == a /\ a
Loop(a) == \A i \in 1..3 : a
Let(a) == LET y == a IN y /\ y
Nested(a) == Once(a) /\ Once(a)
Init == x = 0
Next == x < 1 /\ x' = x + 1 /\ Once(PrintT(<<"next", x>>)) /\ Twice(PrintT(<<"next2", x>>))
Inv == /\ Once(PrintT(<<"once", x>>))
       /\ Twice(PrintT(<<"twice", x>>))
       /\ Loop(PrintT(<<"loop", x>>))
       /\ Let(PrintT(<<"let", x>>))
       /\ Nested(PrintT(<<"nested", x>>))
====
