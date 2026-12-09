---- MODULE Prints ----
\* the ASSUMEs print as TLC evaluates them, before it computes any state
EXTENDS Naturals, TLC

VARIABLE x

ASSUME PrintT("hello")
ASSUME Print(<<1, "a">>, TRUE)

Init == x = 0
Next == x' = (x + 1) % 2
====
