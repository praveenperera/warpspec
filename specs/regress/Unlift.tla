---- MODULE Unlift ----
EXTENDS Naturals, Sequences
CONSTANTS A, B
VARIABLES q, r, colors, sets
Init == /\ q = << >>
        /\ r = << >>
        /\ colors = <<A, B>>
        /\ sets = <<{A}, {B}>>
Next == /\ Len(q) < 2
        /\ q' = Append(q, [i \in 1..(Len(q) + 1) |-> B])
        /\ r' = Append(r, [i \in 1..(Len(q) + 1) |-> {A,B}])
        /\ colors' = IF Len(q) = 0 THEN colors ELSE [colors EXCEPT ![1] = q[1][1]]
        /\ sets' = IF Len(q) = 0 THEN sets ELSE [sets EXCEPT ![1] = r[1][1]]
TypeOK == /\ q \in Seq(Seq({A,B}))
          /\ r \in Seq(Seq(SUBSET {A,B}))
          /\ colors \in Seq({A,B})
          /\ sets \in Seq(SUBSET {A,B})
Inv == colors[1] = A \/ sets[1] # {A,B}
====
