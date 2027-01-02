---- MODULE Live ----
EXTENDS Naturals, Integers, Sequences, FiniteSets, TLC
CONSTANT P
VARIABLE x
Init == x = [i \in 1..90 |-> i]
Next == x' = [x EXCEPT ![1] = (@ + 1) % 5]
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Inv == x[2] = 2
Prop == []<>(x[1] = 3)

====
