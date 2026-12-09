---- MODULE StdCapture ----
\* A named INSTANCE of a standard module gives the standard operator, whatever this module
\* defines or binds as a parameter under the same name; a parameter -. is what -a applies
VARIABLE x
N == INSTANCE Naturals
Q == INSTANCE Sequences
Nat == {0}
Both(Len(_)) == N!+(Q!Len(<<x, x>>), Len(<<x>>))
AllZero(-. _) == \A i \in {0} : -i = 0

ASSUME 1 \in N!Nat /\ 1 \notin Nat /\ Q!Len(<<1, 2, 3>>) = 3
ASSUME AllZero(LAMBDA a : a) /\ ~AllZero(LAMBDA a : 1)

Init == x = 1
Next == x' = IF x = 1 THEN 2 ELSE 1
Inv == /\ x \in N!Nat /\ x \notin Nat
       /\ Both(LAMBDA s : 10) = 12 /\ Q!Len(<<x>>) = 1
       /\ AllZero(LAMBDA a : N!*(a, x)) /\ ~AllZero(LAMBDA a : x)
====
