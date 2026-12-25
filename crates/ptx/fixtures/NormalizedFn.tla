---- MODULE NormalizedFn ----
\* Exercises cached constant-function normalization (multi-bound apply after
\* normalization and lazy-domain EXCEPT after normalization) plus a function
\* built over a runtime-varying domain ([i \in ((0..v) \cup {}) |-> i]).
\* At v = 0, G = G normalizes G so [G EXCEPT ![M] = 1][{}] = 0 succeeds, and
\* DOMAIN [[i \in ((0..v) \cup {}) |-> i] EXCEPT ![M] = 3] = 0..v succeeds.
\* At v = 1, F = F normalizes F into (<<1, 1>> :> 0), so F[<<1, 1, 2>>] stops
\* evaluating Inv with TLC exit 76 (INV_EVAL_ERROR | 1).
\* Because the GPU target does not lower functions built a key at a time over a
\* runtime-varying domain, GPU compilation cleanly declines this spec
\* (DeclineReason::UnsupportedFeature).
EXTENDS Integers
CONSTANT M
VARIABLE v

F == [i \in {1}, j \in {1} |-> 0]
G == [i \in SUBSET {1} |-> 0]

Init == v = 0
Next == v = 0 /\ v' = 1

Inv ==
  /\ G = G
  /\ [G EXCEPT ![M] = 1][{}] = 0
  /\ DOMAIN [[i \in ((0..v) \cup {}) |-> i] EXCEPT ![M] = 3] = 0..v
  /\ IF v = 0 THEN TRUE ELSE F = F /\ F[<<1, 1, 2>>] = 0
====
