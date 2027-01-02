---- MODULE PrintInMessageLoop ----
EXTENDS Naturals, Sequences, TLC
VARIABLES net, n
Init == net = {} /\ n = 0
Msg == [t : {"a", "b"}, v : 0..2]
Send == \E t \in {"a", "b"} : n < 2 /\ net' = net \cup {[t |-> t, v |-> n]} /\ n' = n + 1
Recv == \E m \in net :
          /\ m.t = "a"
          /\ PrintT(<<"got", m.t, m.v>>)
          /\ \E o \in net \ {m} : PrintT(<<"with", o.t, o.v>>) /\ net' = {o}
          /\ n' = n
Next == Send \/ Recv
====
