---- MODULE GroupM ----
\* Defines H and ** again, which GroupA keeps LOCAL
EXTENDS GroupA
H(n) == n * 10
a ** b == a * b
FromM(n) == H(n) + (n ** n) + FromA(n)
====
