---- MODULE IoWrites ----
EXTENDS Naturals, Sequences, TLC, IOUtils, CSV
VARIABLE x
\* A write in a definition nothing uses and a process in an ASSUME, which TLC makes once
\* each at startup, before the ASSUMEs that read their files. TLC: 3 distinct states, 4
\* generated, depth 3; log.csv holds 1#"a" and runs.txt ran, each once
Row == CSVWrite("%1$s#%2$s", <<1, "a">>, "log.csv")
ASSUME IOExec(<<"sh", "-c", "echo ran >> runs.txt">>).exitValue = 0
ASSUME CSVRecords("log.csv") = 1
ASSUME PrintT(Deserialize("runs.txt", [format |-> "TXT", charset |-> "UTF-8"]).stdout)
Init == x = 0
Next == x' = (x + 1) % 3
Inv == x < 3
====
