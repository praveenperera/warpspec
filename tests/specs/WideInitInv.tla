---- MODULE WideInitInv ----
\* An Init of 4,000 states, nearly four chunks of the plain search, whose fifth state breaks
\* Inv
EXTENDS Naturals
VARIABLES x
Init == x \in 1..4000
Next == UNCHANGED x
Inv == x # 5
====
