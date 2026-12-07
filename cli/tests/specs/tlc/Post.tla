---- MODULE Post ----
\* A counter with POSTCONDITIONs, which TLC evaluates once the check is done over the run's
\* counts and the counterexample it printed; tests/tlc.rs checks the exit codes, and
\* tests/check.rs what they print
EXTENDS Naturals, FiniteSets, TLC, TLCExt
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Small == x < 2
Counted == /\ TLCGet("distinct") = 4
           /\ TLCGet("generated") = 4
           /\ TLCGet("diameter") = 4
           /\ TLCGet("stats").diameter = 4
           /\ TLCGet("stats").queue = 0
           /\ TLCGet("level") = 0
           /\ CounterExample = [state |-> {}, action |-> {}]
Miscounted == TLCGet("distinct") = 3
Undefined == TLCGet("distinct") = CHOOSE n \in {} : TRUE
States == /\ PrintT(ToTrace(CounterExample))
          /\ PrintT(Cardinality(CounterExample.action))
          /\ PrintT({a[2].name : a \in CounterExample.action})
Config == PrintT(TLCGet("config"))
\* fails at 2 without bounding x, so the search runs to 3 past it under -continue
NotTwo == x # 2
Totals == PrintT(<<TLCGet("distinct"), TLCGet("diameter"), TLCGet("stats").generated, Cardinality(CounterExample.state)>>)
\* the config record's fields but the fingerprint, which TLC picks at random without -fp
ConfigFields == PrintT(<<TLCGet("config").mode, TLCGet("config").worker, TLCGet("config").deadlock>>)
\* a simulation's fields but where TLC is installed, which warpspec does not know
SimFields == PrintT(<<TLCGet("config").mode, TLCGet("config").traces, TLCGet("config").depth,
    TLCGet("config").aril, TLCGet("config").sched, TLCGet("config").seed,
    TLCGet("config").worker, TLCGet("config").deadlock>>)
====
