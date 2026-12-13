---- MODULE WideLift ----
EXTENDS Naturals, Sequences
VARIABLES q, s, x, log
Init == /\ q = << >>
        /\ s = {1, 64, 65}
        /\ x = 0 /\ log = <<>>
Next == /\ Len(q) < 2
        /\ q' = Append(q, <<s>>)
        /\ s' = s \ {1, 64}
        /\ log' = Append(log, [a |-> x, b |-> x, c |-> x, d |-> x, e |-> x])
        /\ x' = x + 1024
TypeOK == q \in Seq(Seq(SUBSET (1..65)))
          /\ s \in SUBSET (1..65)
Inv == Len(q) < 2
====
