---- MODULE AssertAssume ----
\* An ASSUME whose Assert fails: TLC reports it could not evaluate the assumption (exit 10), though
\* the generator cannot stage the conjunct after it
EXTENDS Naturals, TLC
CONSTANT Limit
VARIABLE x
ASSUME Assert(Limit > 5, "Limit is too small") /\ (CHOOSE n \in Nat : n = Limit) = Limit
Init == x = 0
Next == x' = (x + 1) % Limit
====
