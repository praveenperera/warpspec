---- MODULE CfgValues ----
\* Negative numbers and tuples in the cfg, which warpspec reads and TLC's cfg parser rejects
EXTENDS Integers
CONSTANTS Low, Pair, Weight(_)
VARIABLE x
Init == x = Low
Next == x' = IF x < Pair[1] THEN x + 1 ELSE Low
Values == /\ Low = -2
          /\ Pair = <<0, -1, <<>>>>
          /\ Weight(<<1, -1>>) = -3
          /\ x \in Low..Pair[1]
====
