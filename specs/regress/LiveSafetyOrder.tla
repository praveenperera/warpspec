---- MODULE LiveSafetyOrder ----
\* x = 1 is generated before x = 2, so a one-worker search stops on Second at x = 1,
\* though First, which fails at x = 2, comes earlier in the cfg; under LiveSafetyOrderDead
\* the initial x = 1 deadlocks, but x = 0's successor x = 2 fails Check before it
EXTENDS Integers

VARIABLE x
Init == x = 0
Next == x' = 1 \/ x' = 2
First == x # 2
Second == x # 1
Eventually == <>(x = 1)

InitDead == x \in 0..1
NextDead == x = 0 /\ x' = 2
Check == x # 2
====
