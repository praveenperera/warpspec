---- MODULE AliasAfterWrite ----
\* the ALIAS reads the file the ASSUME's CSVWrite appends to: TLC evaluates it over what its
\* startup read (count = 0 in each state), which tier 0 keeps no record of
EXTENDS Naturals, CSV, TLC
VARIABLE x
Count == CSVRecords("log.csv")
Row == CSVWrite("%s", <<1>>, "log.csv")
ASSUME Row
Init == x = 0
Next == x' = 1
Inv == x = 0
Alias == [x |-> x, count |-> Count]
====
