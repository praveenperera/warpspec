---- MODULE SharedDraw ----
\* TLC draws once for a set that names share (x, y \in S) and for an operator argument
\* an expression reads, however often the definition reads it
EXTENDS Integers, Randomization, FiniteSets, TLC
VARIABLE x
Same(T) == T = T
Twice(e) == <<e, e>>
Rec(e) == [a |-> e, b |-> e]
SingletonOf(T, S) == T \subseteq S /\ T # {} /\ \A u, w \in T : u = w
C == Twice(RandomElement(1..1000))
E == Rec(RandomElement(1..1000))
ASSUME SingletonOf(RandomSubset(1, 1..1000), 1..1000)
ASSUME Same(RandomElement(1..1000))
ASSUME C[1] = C[2] /\ E.a = E.b
ASSUME Cardinality({<<u, w>> : u, w \in RandomSubset(1, 1..1000)}) = 1
ASSUME Cardinality(DOMAIN [u, w \in RandomSubset(1, 1..1000) |-> 0]) = 1
ASSUME \A p \in DOMAIN <<[u, w \in RandomSubset(1, 1..1000) |-> 0]>>[1] : p[1] = p[2]
Init == x = 0
Next == x' = x
Inv == Same(RandomSubset(1, 1..1000)) /\ C[1] = C[2] /\ E.a = E.b
       /\ \A u, w \in RandomSubset(1, 1..1000) : u = w
====
