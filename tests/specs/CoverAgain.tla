---- MODULE CoverAgain ----
(* Where TLC generates states again outside its search, which its coverage counts: on a new
   step of its liveness graph, rebuilding a counterexample and replaying an error *)
EXTENDS Naturals, TLC
VARIABLES x, y
vars == <<x, y>>

Init == x = 0 /\ y \in {0, 1}
Up == x < 3 /\ x' = x + 1 /\ UNCHANGED y
Jump(n) == x = n /\ x' \in {n, n + 2} /\ y' = 1 - y
Back == x = 4 /\ x' = 0 /\ UNCHANGED y
Jumps == \E n \in {1, 2} : Jump(n)
Next == Up \/ Jumps \/ Back
Ends == Up \/ Jumps
Fails == Up \/ Jumps \/ (x = 3 /\ x' = 1 \div y /\ UNCHANGED y)
Spec == Init /\ [][Next]_vars
Fair == Spec /\ WF_vars(Next)

Small == x < 4
Low == x < 3
Half == x + y < 5
Divides == x = 3 => 4 \div y = 4
Steps == [][x' # 4]_vars

Reaches == <>(x = 2)
Returns == []<>(x = 0)
LeadsTo == (x = 1) ~> (x = 0)
Stays == [](x < 4)
Settles == <>[](x < 4)
Once == []((x = 2) => [](x # 1))
Finds == <>(x = 3 \/ 4 \div y = 4)
====
