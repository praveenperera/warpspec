---- MODULE TraceLog ----
\* The trace-validation pattern of EWD998ChanTrace: the behaviors that follow a log, which
\* the spec accepts when the search reaches the log's end, as a POSTCONDITION reads from
\* TLC's counts
EXTENDS Naturals, Sequences, TLC, TLCExt
CONSTANT Log
VARIABLE x, i
Init == x = 0 /\ i = 1
Inc == x' = x + 1
Dbl == x' = 2 * x
\* each step explains the next entry of the log
Next == /\ i <= Len(Log)
        /\ Inc \/ Dbl
        /\ x' = Log[i]
        /\ i' = i + 1
Matched == <<1, 2, 4, 5>>
Unmatched == <<1, 2, 7, 8>>
TraceAccepted ==
    LET d == TLCGet("stats").diameter IN
    IF d - 1 = Len(Log) THEN TRUE
    ELSE Print(<<"Failed matching the trace to (a prefix of) a behavior:", Log[d]>>, FALSE)
====
