---- MODULE CoverKeyed ----
(* What TLC's liveness steps generate again where a VIEW or a SYMMETRY merges states *)
EXTENDS Naturals, TLC
CONSTANT P
VARIABLES on, n, log
vars == <<on, n, log>>
Init == on = {} /\ n = 0 /\ log = 0
Add(p) == p \notin on /\ on' = on \cup {p} /\ n' = n + 1 /\ log' = (log + 1) % 3
Drop(p) == p \in on /\ on' = on \ {p} /\ n' = n - 1 /\ log' \in {log, 2}
Next == \E p \in P : Add(p) \/ Drop(p)
Spec == Init /\ [][Next]_vars
Fair == Spec /\ WF_vars(Next)
Seen == <<on, n>>
Perms == Permutations(P)
Fills == <>(n = 2)
Empties == []<>(n = 0)
Leads == (n = 1) ~> (n = 0)
Below == n < 2
Leaves == (n = 1) ~> (n # 1)
Odd == []<>(n \in {1, 3})
Reaches == <>(n = 1)
Small == n < 3
====
