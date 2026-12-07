---- MODULE NativeOverride ----
EXTENDS Integers, Folds
VARIABLE x
Replacement(op(_,_), base, f(_), choose(_), S) == 42
Init == x = 0
Next == UNCHANGED x
Inv == x = 0 /\ MapThenFoldSet(LAMBDA a,b : a+b, 0,
          LAMBDA a : a, LAMBDA S : CHOOSE a \in S : TRUE, {1,2}) = 3
====
