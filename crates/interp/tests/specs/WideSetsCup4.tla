---- MODULE WideSetsCup4 ----
EXTENDS Naturals
VARIABLE x

Init == x = 0
Next == x' = x
Inv == ({x, x + 1} \cup {x + 2, x + 3}) = 0..3
====
