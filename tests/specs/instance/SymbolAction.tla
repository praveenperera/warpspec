---- MODULE SymbolAction ----
\* Prefix and infix operators whose bodies are actions, applied in Next
EXTENDS Naturals
VARIABLE x
-. a == a' = (a + 1) % 3
a ++ b == a' = b

Init == x = 0
Next == -x \/ x ++ 0
Inv == x \in 0..2
====
