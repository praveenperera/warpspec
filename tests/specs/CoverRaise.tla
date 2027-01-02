---- MODULE CoverRaise ----
(* A check that raises on a successor Next has built, which TLC counts before it checks it *)
EXTENDS Integers, Sequences, TLC
CONSTANTS a, b
VARIABLES x, y, p
vars == <<x, y, p>>

Init == x = 0 /\ y \in {0, 1} /\ p \in {a, b}
Flat(n) == x < 3 /\ x' = x + 1 /\ y' = n /\ p' = p
Turn == x < 3 /\ x' = x + 1 /\ y' = 1 - y /\ p' = p
Back == x = 2 /\ x' = 0 /\ UNCHANGED <<y, p>>
Next == (\E n \in {0, 1} : Flat(n)) \/ Turn \/ Back
Loose == (\E n \in {0, 1} : Flat(n)) \/ (x = 1 /\ x' = 7 /\ p' = p)
Spec == Init /\ [][Next]_vars
Perms == Permutations({a, b})

Third == <<x, p, 6 \div (3 - x)>>
First == <<x, p, 6 \div (1 - x)>>
Late == <<x, IF x + y < 3 THEN 0 ELSE <<1, 2>>[x + y]>>
Fits == 6 \div (3 - x) > 0
Steps == 6 \div (3 - x' - y') > 0
Bounded == 6 \div (3 - x - y) > 0
Odd == IF x = 2 THEN x ELSE TRUE
Keep == ~(x = 2 /\ y = 1)
Returns == []<>(x = 0)
Goes == [][6 \div (3 - x') > 0]_vars
====
