------------------------ MODULE ViewSharedFrontier ------------------------
\* Two distinct frontier states at depth 1 (x = 1 and x = 2) both transition to
\* depth-2 states sharing one view (`y = 1`): x = 1 moves to (x = 1, y = 1),
\* which holds Inv, while x = 2 moves to (x = 2, y = 1), which violates Inv.
\* With one worker TLC expands x = 1 first, keeps (1, 1) for the shared view,
\* and passes with 3 distinct states of 4 generated at depth 2. On a GPU (or
\* multiple workers) separate threads expand x = 1 and x = 2 concurrently and
\* race to insert the shared view: whichever wins sets the verdict, and a
\* winning (2, 1) reports a real Inv violation.
EXTENDS Naturals

VARIABLES x, y

Init == x \in {1, 2} /\ y = 0

Next == y = 0 /\ x' = x /\ y' = 1

View == IF y = 0 THEN x ELSE 10

Inv == ~(x = 2 /\ y = 1)
=============================================================================
