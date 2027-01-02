---- MODULE Doubles ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Wide == 1..10000
Big == [a : 1..100, b : 1..100]
Pairs == (1..100) \X (1..100)
Even == {2 * i : i \in 1..5000}
S(n) == [i \in 1..n |-> i + x]
Init == x = <<>>
Next == Len(x) < 1000 /\ x' = [i \in 1..(Len(x) * 2 + 1) |-> i]
Twice == Len(x \o x) = 2 * Len(x)
Rest == Len(SubSeq(x, 2, Len(x))) <= Len(x)
Some == Len(SelectSeq(x, LAMBDA e : e > 3)) \in {0, Len(x) - 3}
====
