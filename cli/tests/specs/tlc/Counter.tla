---- MODULE Counter ----
\* Small models of one counter, each cfg giving one of TLC's exit codes; tests/tlc.rs checks
\* that `warpspec tlc` and `warpspec check` exit with the code TLC does
EXTENDS Naturals
CONSTANT Limit
VARIABLE x
ASSUME Limit > 0
Init == x = 0
Next == x' = (x + 1) % Limit
\* deadlocks at 2
Climb == x < 2 /\ x' = x + 1
\* cannot compute a successor of 2
Jump == x' = <<1, 2, 3>>[x + 1]
Spec == Init /\ [][Next]_x
Small == x < 3
Bounded == x < 2
\* cannot be evaluated at 2
Indexed == <<1, 2>>[x + 1] > 0
StartsAtOne == x = 1
Increases == [][x' > x]_x
AlwaysBounded == [](x < 2)
AlwaysOne == [][](x = 1)
\* [](x < 2) through its name, which TLC checks through its tableau, not as an invariant
BoxedName == []AlwaysBounded
ReachesFive == <>(x = 5)
\* holds, until a cfg replaces Loose with AlwaysBounded under the box
Loose == [](x <= 2)
BoxedLoose == []Loose
====
