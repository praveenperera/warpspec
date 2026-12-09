---- MODULE Log ----
\* A counter stored into a sequence, whose element universe cannot list TLC's whole range
EXTENDS Naturals, Sequences
VARIABLES x, log
Init == x = 0 /\ log = <<>>
Next == x < 3 /\ x' = x + 1 /\ log' = Append(log, x)
====
