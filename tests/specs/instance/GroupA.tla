---- MODULE GroupA ----
EXTENDS Naturals
LOCAL H(n) == n + 1
LOCAL a ** b == a + b
FromA(n) == H(n) + (n ** n)
====
