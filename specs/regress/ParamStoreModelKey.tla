---- MODULE ParamStoreModelKey ----
EXTENDS Integers, Sequences
CONSTANT NULL
VARIABLE s
Set(p, e) == p' = e
Init == s = [i \in {1} |-> 0]
Next == Set(s, <<5>>)
Inv == [s EXCEPT ![NULL] = 42] = s
====
