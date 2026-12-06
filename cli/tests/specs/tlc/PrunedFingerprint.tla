---- MODULE PrunedFingerprint ----
\* TLC fingerprints only a successor the constraints keep, and under a VIEW only the view
EXTENDS Integers
VARIABLES x, n
Init == x = 0 /\ n = 0
Next == IF {1} \in SUBSET (1..31)
        THEN x' = SUBSET (SUBSET (1..32)) /\ n' = 1
        ELSE x' = 2 /\ n' = 1
Keep == n = 0
KeepStep == n' = 0
Key == n
====
