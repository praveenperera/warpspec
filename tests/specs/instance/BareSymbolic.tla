---- MODULE BareSymbolic ----
\* A bare INSTANCE brings the operators in under their symbols, and a LOCAL one hides them
\* from the modules that extend this one
EXTENDS Naturals
VARIABLES x
INSTANCE SymOps WITH K <- 3, v <- x
ASSUME 1 ++ 2 = 6 /\ -.(4) = 6 /\ 3^+ = 6 /\ Uses(2) = 18
Init == x = 0
Next == Bump
Inv == x \in 0..6
====
