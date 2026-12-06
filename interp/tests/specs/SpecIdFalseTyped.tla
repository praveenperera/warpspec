---- MODULE SpecIdFalseTyped ----
\* TLC applies Id and stops on FALSE (exit 151); with an invariant the compiled tiers
\* once compiled the spec and passed
EXTENDS Naturals
VARIABLE x
TypeOK == x \in 0..1
Id(b) == b
Spec == (x = 0) /\ [][x' = x]_x /\ Id(FALSE)
====
