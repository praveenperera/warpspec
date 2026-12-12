---- MODULE WideTableau ----
\* negating P gives seven eventualities to expand in the tableau
VARIABLE x
Init == x = 0
Next == UNCHANGED x
P == [](x = 0) \/ [](x = 1) \/ [](x = 2) \/ [](x = 3) \/ [](x = 4) \/ [](x = 5) \/ [](x = 6)
====
