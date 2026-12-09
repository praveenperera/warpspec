---- MODULE GeneratedSite ----
\* Each action's error comes once TLC has generated its successor (GENERATED_SITE): from x = 0,
\* A's y is a lazy \cap TLC fails to fingerprint; from x = 1, the CONSTRAINT indexes <<1>> at
\* 3; from x = 2, the ACTION_CONSTRAINT indexes it at 4
EXTENDS Integers
VARIABLES x, y
Init == x \in 0..2 /\ y = {}
A == x = 0 /\ x' = 5 /\ y' = ((SUBSET {0}) \cap ({0} \X {0}))
B == x = 1 /\ x' = 3 /\ y' = {}
C == x = 2 /\ x' = 4 /\ y' = {}
Next == A \/ B \/ C
Keep == x < 3 \/ x = 5 \/ <<1>>[x] = 1
Act == x' # 4 \/ <<1>>[x'] = 1
====
