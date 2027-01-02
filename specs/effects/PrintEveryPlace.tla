---- MODULE PrintEveryPlace ----
\* Init, a guard, both constraints, VIEW, an invariant, an action property and ALIAS all print
EXTENDS Naturals, TLC
VARIABLES x, y
Say(tag) == PrintT(<<tag, x, y>>)
Init == x \in 0..1 /\ y = 0 /\ Say("init")
Next == /\ Say("next")
        /\ \/ x < 2 /\ x' = x + 1 /\ y' = y
           \/ y < 2 /\ y' = y + 1 /\ x' = x
Con == Say("constraint") /\ x < 2
Act == PrintT(<<"action", x, y, x', y'>>)
Key == IF PrintT(<<"view", x, y>>) THEN <<x, y>> ELSE <<y, x>>
Inv == Say("invariant") /\ y < 2
Step == [][PrintT(<<"step", x, x'>>) /\ x' >= x]_<<x, y>>
Seen == [x |-> x, sum |-> x + y, said |-> Say("alias")]
====
