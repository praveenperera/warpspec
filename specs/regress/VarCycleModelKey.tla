---- MODULE VarCycleModelKey ----
EXTENDS Integers, Sequences
CONSTANT NULL
VARIABLES s, t
Init == s = [i \in {1} |-> 0] /\ t = <<5>>
Next == s' = t /\ t' = s
Inv == [s EXCEPT ![NULL] = 42] = s
====
