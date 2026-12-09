---- MODULE LocalSymbolic ----
\* LOCAL infix and prefix operators of two extended modules share symbols with each other and
\* with the standard modules' operators the root uses; each module sees only its own
EXTENDS LocalA, LocalB, Integers, Sequences
VARIABLE n
ASSUME UseA(1) = 1101
ASSUME UseB(3) = 203
ASSUME -3 = 0 - 3 /\ Len(<<1, 2>>) = 2

Init == n = 0
Next == n' = (n + 1) % 4
Inv == UseA(n) = 1101 /\ UseB(n) = 200 + n /\ -n <= 0
====
