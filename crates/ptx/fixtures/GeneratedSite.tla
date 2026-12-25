---- MODULE GeneratedSite ----
\* In TLC, each action's error occurs after generating its successor: from x = 0, A's y' is a
\* heterogeneous lazy \cap that fails to fingerprint; from x = 1, CONSTRAINT Keep indexes <<1>>
\* at 3; from x = 2, Keep indexes <<1>> at 4 before ACTION_CONSTRAINT Act runs.
\* In compiled LIR/PTX, A lowers as Trap(MixedKinds) with NO_SITE for interpreter handoff, while
\* B (x = 1) and C (x = 2) generate their successor and fail CONSTRAINT Keep with GENERATED_SITE.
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
