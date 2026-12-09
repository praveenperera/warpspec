---- MODULE InitBad ----
\* An initial state, x = 5, breaks every check, which TLC reports inside Init by that state
EXTENDS Naturals
VARIABLE x
Init == x \in {0, 5}
Next == x' = x
Inv == x < 5
Inv2 == x # 5
Prop == x < 5
Safe == [](x < 5)
====
