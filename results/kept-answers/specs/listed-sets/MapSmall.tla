---- MODULE MapSmall ----
EXTENDS Integers, Sequences, TLC
CONSTANTS A, B, C
VARIABLES s, n
Div == 1 \div 0 = 1
Hd == Head(<<>>) = 1
Init == n = 0 /\ s \in {k \in {a * 100 + b : a \in 0..59, b \in 0..59} : 1 \div (k - 3040) < 0}
Next == UNCHANGED <<s, n>>
Inv == TRUE
====
