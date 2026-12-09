---- MODULE LocalA ----
EXTENDS Naturals
LOCAL a ++ b == a + b
LOCAL -. a == 100 - a
LOCAL Len(n) == n + 1000
UseA(n) == (n ++ 1) + -n + Len(0)
====
