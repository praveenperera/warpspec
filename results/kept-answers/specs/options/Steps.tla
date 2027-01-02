---- MODULE Steps ----
EXTENDS Naturals, Sequences, TLC
VARIABLES x, s
Init == x = 0 /\ s = <<>>
Next == x < 6 /\ x' = x + 1 /\ s' = IF Len(s) < 2 THEN Append(s, x) ELSE s
Spec == Init /\ [][Next]_<<x, s>>
Fair == Spec /\ WF_<<x, s>>(Next)
Small == x < 5
Low == x < 99
ReachesNine == <>(x = 9)
NeverFive == [](x # 5)
OddView == x
Shown == [x |-> x, twice |-> 2 * x]
====
