---- MODULE ManyChecks ----
\* Each \A over the processes splits into a check per process, so one property is many
\* checks of one graph, some of which fail
EXTENDS Naturals
CONSTANTS N, M
VARIABLE x
P == 1..N
Init == x = [i \in P |-> 0]
Inc(i) == x' = [x EXCEPT ![i] = (x[i] + 1) % M]
Next == \E i \in P : Inc(i)
Spec == Init /\ [][Next]_x /\ \A i \in P : WF_x(Inc(i))
Back == \A i \in P : []<>(x[i] = 0)
Leads == \A i \in P : (x[i] = 1) ~> (x[i] = 0)
Settles == \A i \in P : <>[](x[i] = 0)
====
