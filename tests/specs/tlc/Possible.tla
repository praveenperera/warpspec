---- MODULE Possible ----
\* _POSSIBLE predicates: each must hold on some state or step the search meets
EXTENDS Naturals, _Possible
VARIABLE x

Init == x = 0
Next == x' = (x + 1) % 3
Spec == Init /\ [][Next]_x
OnlyInit == Init /\ [][FALSE]_x

\* state predicates; x is never 5
AtOne == x = 1
AtTwo == x = 2
Never == x = 5

\* actions; x never jumps by 2
Wrap == x = 2 /\ x' = 0
Jump == x' = x + 2

Small == x < 2
NoZero == x' # 0
NotTwo == x # 2
Live == <>(x = 2)
Twice(p) == p

Counted == DOMAIN _Counts = {"AtOne", "Wrap"} /\ _Counts["AtOne"] = 1 /\ _Counts["Wrap"] = 1

\* TLC rejects a constant, and cannot see a LOCAL definition from the module it generates
Constant == TRUE
LOCAL Hidden == x = 0
====
