---- MODULE LocalB ----
EXTENDS Naturals
LOCAL a ++ b == a * b
LOCAL -. a == 200 - a
UseB(n) == (n ++ 2) + -n
====
