---- MODULE StartupSubstituted ----
EXTENDS TLC, CSV
VARIABLE x
CONSTANT C
\* The cfg's C <- B makes TLC write out.csv for the substitution and again for each
\* definition, in module order. TLC: 1 distinct state, 2 generated, depth 1, and out.csv
\* holds the lines 2, 1 and 2
A == CSVWrite("%s", <<1>>, "out.csv")
B == CSVWrite("%s", <<2>>, "out.csv")
ASSUME C
Init == x = 0
Next == x' = x
====
