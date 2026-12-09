---- MODULE SymOps ----
\* Infix, prefix and postfix operators, which a named instance reaches as I!op
EXTENDS Naturals
CONSTANT K
VARIABLE v
a ++ b == a + b + K
-. a == 10 - a
a ^+ == a * 2
Uses(n) == (n ++ 1) + -n + n^+
Bump == v' = (v ++ 0) % 7
Keep == v' = v
====
