---- MODULE CoverInit ----
(* The states Init gives and those it rejects once every variable has its value, which TLC's
   coverage counts apart *)
EXTENDS Naturals, TLC
CONSTANTS a, b
VARIABLES x, y
vars == <<x, y>>
Both == x \in {a, b} /\ y = 0
Filter == x \in {a, b} /\ y \in 0..3 /\ y # 2 /\ y < 3
Early == y \in 0..3 /\ y # 2 /\ x \in {a, b}
Twice == \/ x \in {a, b} /\ y \in 0..1 /\ y = 0
         \/ x = a /\ y \in 0..2 /\ (y = 1 \/ y = 2)
Some == \E i \in 0..3 : y = i /\ x = a /\ i % 2 = 0
Given == x = a /\ y \in {0, 1, 1 + 0, 2 - 1} /\ x \in {a, b} /\ (IF y = 0 THEN TRUE ELSE x # a)
Lets == LET k == 2 IN y \in 0..k /\ x = b /\ y >= 1
Inner(v) == v \in 0..2 /\ v # 1
Passes == x = a /\ Inner(y) /\ TRUE
Swapped == y \in 0..2 /\ Inner(y) /\ x \in {a, b}
Stay == UNCHANGED vars
Step == y' = (y + 1) % 4 /\ x' = x
Seen == y
Perms == Permutations({a, b})
Small == y < 1
Fine == y < 9
Low == y < 2
Evens == [][y' # y]_vars
Comes == <>(y = 0)
====
