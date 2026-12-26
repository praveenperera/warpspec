---- MODULE GeneratedSite ----
\* In TLC, each action's error occurs after generating its successor: from x = 0, A's y' is a
\* heterogeneous lazy \cap that fails to fingerprint; from x = 1, CONSTRAINT Keep indexes <<1>>
\* at 3; from x = 2, Keep accepts x' = 4 and ACTION_CONSTRAINT Act indexes <<1>> at 4.
\* In compiled LIR/PTX, A lowers as Trap(MixedKinds) with NO_SITE for interpreter handoff, B
\* (x = 1) fails CONSTRAINT Keep with GENERATED_SITE, and C (x = 2) fails ACTION_CONSTRAINT Act
\* with GENERATED_SITE.
EXTENDS Integers
VARIABLES x, y
Init == x \in 0..2 /\ y = {}
A == x = 0 /\ x' = 5 /\ y' = ((SUBSET {0}) \cap ({0} \X {0}))
B == x = 1 /\ x' = 3 /\ y' = {}
C == x = 2 /\ x' = 4 /\ y' = {}
Next == A \/ B \/ C
Keep == x < 3 \/ x = 4 \/ x = 5 \/ <<1>>[x] = 1
Act == x' # 4 \/ <<1>>[x'] = 1
====
