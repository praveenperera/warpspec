---- MODULE CardWrap ----
EXTENDS Integers, FiniteSets
VARIABLE x
Init == x = 0
Next == x' = x
Inv == x = 0 /\ Cardinality((1..3) \X (1..5) \X (1..17) \X (1..257) \X (1..641) \X (1..65537) \X (1..6700417)) = -1
====
