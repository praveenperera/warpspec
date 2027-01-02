---- MODULE Long1000 ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Wide == 1..10000
Big == [a : 1..100, b : 1..100]
Pairs == (1..100) \X (1..100)
Even == {2 * i : i \in 1..5000}
S(n) == [i \in 1..n |-> i + x]
Init == x = 1
Next == x < 4 /\ x' = x + 1
LenOf == Len(S(1000)) = 1000
AppendOf == Append(S(1000), x)[1000 + 1] = x
ConcatOf == (S(1000) \o <<x, 5>>)[1000 + 2] = 5
BeforeOf == Len(<<x>> \o S(1000)) = 1000 + 1
TailOf == Tail(S(1000))[1000 - 1] = 1000 + x
UpdateOf == [S(1000) EXCEPT ![x] = 0][x] = 0
KeyOf == [q \in {S(1000)} |-> x][S(1000)] = x
DiffersOf == S(1000) # <<x, x>>
====
