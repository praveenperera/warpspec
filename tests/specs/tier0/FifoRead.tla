---- MODULE FifoRead ----
\* reads a named pipe, which gives what it holds to one reader: TLC rereads it each time it
\* evaluates the read, so every engine refuses it before it opens it
EXTENDS Naturals, CSV, TLC
VARIABLE x
N == CSVRecords("in.fifo")
ASSUME CSVWrite("%1$s", <<1>>, "out.csv")
Init == x = N
Next == UNCHANGED x
Inv == x = 2
====
