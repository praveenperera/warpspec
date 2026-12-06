---- MODULE StandardOverride ----
\* The cfg replaces a standard module's operator wherever the spec applies it
EXTENDS Naturals
VARIABLE x
Left(a, b) == a
Id(a) == a
Init == x = 0
Next == x' = (x + 1) % 3
Inv == x + 1 = x
Startup == 0 + 1 = 1
====
