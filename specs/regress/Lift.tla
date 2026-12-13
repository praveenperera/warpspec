---- MODULE Lift ----
EXTENDS Naturals, Sequences
VARIABLES q, s
Init == /\ q = << >>
        /\ s = {1, 64, 65}
Next == /\ Len(q) < 2
        /\ q' = Append(q, <<s>>)
        /\ s' = s \ {1, 64}
TypeOK == q \in Seq(Seq(SUBSET (1..65)))
          /\ s \in SUBSET (1..65)
Inv == Len(q) < 2
====
