---- MODULE SubsetFingerprint ----
\* TLC cannot list a SUBSET of 32 elements to fingerprint the successor holding it
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == IF {1} \in SUBSET (1..31) THEN x' = SUBSET (SUBSET (1..32)) ELSE x' = 2
====
