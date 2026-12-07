---- MODULE Kinds ----
EXTENDS Integers, TLC, Sequences
VARIABLES a, b, c, d, e, f, g, h, i
Init == /\ a = 1..2
        /\ b = [{1} -> {2}]
        /\ c = [f1 : {1}]
        /\ d = {1} \X {2}
        /\ e = SUBSET {1}
        /\ f = <<1..2>>
        /\ g = [r |-> 1..2]
        /\ h = {1..2, 3..4}
        /\ i = [k \in 1..2 |-> 1..k]
Next == UNCHANGED <<a,b,c,d,e,f,g,h,i>>
Inv == a = {}
====
