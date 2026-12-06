------------------------ MODULE ViewFrontierFail ------------------------
\* ViewSharedFrontier with the invariant turned around: x = 1 and x = 2 at depth 1
\* both move to states sharing one view, and now the one x = 1 reaches, (1, 1),
\* violates Inv. TLC with one worker expands x = 1 first, keeps (1, 1) for the
\* shared view and reports the violation; a search that lets x = 2's successor win
\* the view passes, which TLC with one worker never does
EXTENDS Naturals

VARIABLES x, y

Init == x \in {1, 2} /\ y = 0

Next == y = 0 /\ x' = x /\ y' = 1

View == IF y = 0 THEN x ELSE 10

Inv == ~(x = 1 /\ y = 1)
=============================================================================
