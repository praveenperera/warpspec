---- MODULE InstStoreModelKey ----
EXTENDS Integers, Sequences
CONSTANT NULL
VARIABLE s
I == INSTANCE InstStoreModelKeyInner WITH y <- s
Init == s = [i \in {1} |-> 0]
Next == I!Step
Inv == [s EXCEPT ![NULL] = 42] = s
====
