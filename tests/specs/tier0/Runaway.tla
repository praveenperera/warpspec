---- MODULE Runaway ----
\* A counter and a log with no bound in Init, Next or a TypeOK: the compiled model encodes
\* the counter up to 31 and the log up to a guessed length, overflows first, and stops with
\* an encoding overflow, while TLC reaches the violation at x = 40. TLC: Inv violated after
\* 41 states
EXTENDS Naturals, Sequences
VARIABLES x, log
Init == x = 0 /\ log = <<>>
Next == x' = x + 1 /\ log' = Append(log, x % 3)
Inv == x # 40
====
