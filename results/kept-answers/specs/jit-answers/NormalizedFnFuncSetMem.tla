---- MODULE NormalizedFnFuncSetMem ----
EXTENDS Integers
CONSTANT m
VARIABLE v
Init == v = 0
Next == v = 0 /\ v' = 1
F == [i \in SUBSET {1}, j \in {1} |-> 0]
Inv == IF v = 0 THEN TRUE ELSE F \in [((SUBSET {1}) \X {1}) -> {0}] /\ F[<<{},1,2>>] = 0
====
