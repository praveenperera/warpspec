---- MODULE CdotNested ----
\* a composition inside the first action of a Boolean composition is a Boolean too, as TLC
\* builds that action's successors with its successor walk, which once every variable is
\* assigned tests the conjuncts left as Booleans
EXTENDS Integers
VARIABLE x
Init == x = 0
NextOne == x' = 1
NextUp == x' = x + 1
Inner == (x' = 1) \cdot (x' = 0)
Outer == ((x' = 0) /\ Inner) \cdot (x' = 1)
Prop == [][~Outer]_x
Inv == x /= 2
====
