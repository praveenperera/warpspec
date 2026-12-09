---- MODULE LaterAction ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Big == x' = 2
Div == x' = 1 \div x
Next == Big \/ Div
Small == x < 2
Seen == x = 2
Never == x = 3
====
