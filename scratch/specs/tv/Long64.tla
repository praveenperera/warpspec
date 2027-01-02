---- MODULE Long64 ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Wide == 1..10000
Big == [a : 1..100, b : 1..100]
Pairs == (1..100) \X (1..100)
Even == {2 * i : i \in 1..5000}
S(n) == [i \in 1..n |-> i + x]
Init == x = 1
Next == x < 4 /\ x' = x + 1
LenOf == Len(S(64)) = 64
AppendOf == Append(S(64), x)[64 + 1] = x
ConcatOf == (S(64) \o <<x, 5>>)[64 + 2] = 5
BeforeOf == Len(<<x>> \o S(64)) = 64 + 1
TailOf == Tail(S(64))[64 - 1] = 64 + x
UpdateOf == [S(64) EXCEPT ![x] = 0][x] = 0
KeyOf == [q \in {S(64)} |-> x][S(64)] = x
DiffersOf == S(64) # <<x, x>>
====
