---- MODULE Ladder ----
\* Two counters that climb past the generator's default 5-bit integers but stay within
\* 8 signed bits, with three actions of different shapes: TLC finds 5850 distinct states,
\* 16386 generated, depth 60 (Ladder.cfg); Small fails in a 41-state trace (LadderBad.cfg);
\* and Stuck deadlocks after 47 states at x = 102, y = 60 (LadderStuck.cfg)
EXTENDS Integers
CONSTANT Cap
VARIABLES x, y
Init == x = 0 /\ y = 0
Up == x < Cap /\ x' = x + 3 /\ y' = y
Side == y < 60 /\ y' = y + 5 /\ x' = x
Down == x > 20 /\ x' = x - 7 /\ y' = (y * 2) % 61
Next == Up \/ Side \/ Down
Stuck == Up \/ Side
Small == x + y < 150
====
