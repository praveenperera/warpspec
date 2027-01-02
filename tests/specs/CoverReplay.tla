---- MODULE CoverReplay ----
(* After an error TLC takes every step of the state it stopped at again. An error of a new
   state's check does not come back there, as the state is old by then, so the replay goes on to
   successors the search never reached, and its counts, lists and graphs show them *)
EXTENDS Integers, TLC
CONSTANTS a, b
VARIABLES x, y, p
vars == <<x, y, p>>

Init == x = 0 /\ y = 0 /\ p \in {a, b}
Up == x < 2 /\ x' \in {x + 1, x + 2} /\ y' = 0 /\ p' = p
Hop(s) == x = 1 /\ x' = s /\ y' \in {0, 1} /\ p' \in {a, b}
Next == Up \/ \E s \in {5, 9, 2, 7, 8} : Hop(s)
Breaks == Next \/ (x = 1 /\ x' = 1 \div y /\ UNCHANGED <<y, p>>)
Spec == Init /\ [][Next]_vars

Nine == x = 9 => 1 \div (x - 9) = 1
NineEight == x \in {8, 9} => 1 \div (x - x) = 1
NineThenSeven == (x = 9 => 1 \div (x - 9) = 1) /\ x # 7
Keep == x # 7
Below == y' = 0
View == <<x, p>>
Perms == Permutations({a, b})
Shown == [at |-> x, level |-> TLCGet("level"), p |-> p]

Steps == [][x' = 9 => 1 \div (x' - 9) = 1]_vars
Returns == []<>(x = 0)
StateRaises == []<>(6 \div (2 - x) > 0)
StepRaises == []<><<6 \div (2 - x') > 0>>_vars
TableauRaises == [](x = 1 => <>(6 \div (2 - x) > 0))
====
