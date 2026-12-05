---- MODULE LivePureOrderCdot ----
\* LivePureOrder with a composition in the property, which TLC checks on the step the same way
EXTENDS LivePureOrder
A == x' = x + 1
B == x' # x
CdotProp == [][A \cdot B]_x
====
