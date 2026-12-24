---- MODULE WideRow ----
EXTENDS Naturals
VARIABLES a, b, left, right
vars == <<a, b, left, right>>
Slots == 0..63
Init == /\ a = 0 /\ b = 0
        /\ left = [i \in Slots |-> 0]
        /\ right = [i \in Slots |-> 0]
Next == \/ /\ a < 250 /\ a' = a + 1
           /\ left' = [left EXCEPT ![a % 64] = @ + 1]
           /\ UNCHANGED <<b, right>>
        \/ /\ b < 250 /\ b' = b + 1
           /\ right' = [right EXCEPT ![b % 64] = @ + 1]
           /\ UNCHANGED <<a, left>>
        \/ UNCHANGED vars
TypeOK == /\ a \in 0..250 /\ b \in 0..250
          /\ left \in [Slots -> 0..255] /\ right \in [Slots -> 0..255]
Spec == Init /\ [][Next]_vars
====
