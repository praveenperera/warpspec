---- MODULE Scoped ----
\* The cfg's `X = [M] 5` gives the value to M's X and to every INSTANCE copy of it, whatever
\* the copy substitutes, and so to Y, which reads X
EXTENDS M
I == INSTANCE M WITH C <- 10
VARIABLE v
Init == v = 0
Next == v' = (v + 1) % 2
Inv == <<X, Y, I!X, I!Y>> = <<5, 10, 5, 10>>
Unscoped == <<X, Y, I!X, I!Y>> = <<2, 4, 11, 22>>
====
