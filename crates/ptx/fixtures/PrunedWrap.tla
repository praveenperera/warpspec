---- MODULE PrunedWrap ----
\* x has no bound, so the packed layout gives it room past the last value the analysis
\* followed. Odd's successor is one both constraints prune, and near the end of that room it
\* leaves the encoding: its slot stops on the encoding (a Next fault, with no constraint
\* flag) before either constraint reads the value
EXTENDS Integers
VARIABLE x
Init == x = 0
Odd == x' = x + 3
Even == x' = x + 2
Next == Odd \/ Even
Keep == x % 2 = 0
AC == x' # x + 3
====
