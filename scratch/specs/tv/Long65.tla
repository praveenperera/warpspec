---- MODULE Long65 ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Wide == 1..10000
Big == [a : 1..100, b : 1..100]
Pairs == (1..100) \X (1..100)
Even == {2 * i : i \in 1..5000}
S(n) == [i \in 1..n |-> i + x]
Init == x = 1
Next == x < 4 /\ x' = x + 1
LenOf == Len(S(65)) = 65
AppendOf == Append(S(65), x)[65 + 1] = x
ConcatOf == (S(65) \o <<x, 5>>)[65 + 2] = 5
BeforeOf == Len(<<x>> \o S(65)) = 65 + 1
TailOf == Tail(S(65))[65 - 1] = 65 + x
UpdateOf == [S(65) EXCEPT ![x] = 0][x] = 0
KeyOf == [q \in {S(65)} |-> x][S(65)] = x
DiffersOf == S(65) # <<x, x>>
====
