---- MODULE CfgSymbols ----
\* The cfg replaces the definitions of operator symbols: infix, a backslash infix and postfix
EXTENDS Naturals
CONSTANT N
VARIABLE x
a ++ b == a + b
a (-) b == a - b
a ^+ == a + 1
a ** b == (a + b) % N
Plus(a, b) == (a + b) % N
Minus(a, b) == (a + N - b) % N
Same(a) == a
Init == x = 0
Next == x' = ((x ++ 1) (-) 0)^+
Inv == x < N
====
