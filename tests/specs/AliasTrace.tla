---- MODULE AliasTrace ----
\* One counterexample printed through a different ALIAS by each AliasTrace*.cfg, against TLC's
\* logs in results/tlc/regress/alias_trace_*-w1.log
EXTENDS Naturals, Sequences, TLC
VARIABLES pc, count, log, secret

Init == pc = "start" /\ count = 0 /\ log = <<>> /\ secret = 7
Bump == Len(log) < 3 /\ pc' = "busy" /\ count' = count + 1 /\ log' = Append(log, count) /\ UNCHANGED secret
Drop == count > 0 /\ pc' = "idle" /\ count' = count - 1 /\ log' = log /\ secret' = secret - 1
Next == Bump \/ Drop
Small == count < 3

\* derived fields in an order that is not alphabetical, the next state's count through a prime,
\* and the internal secret hidden
Derived == [total |-> count, pc |-> pc, history |-> log, next |-> count', label |-> "say \"hi\""]
\* TLC writes each field through a Java format string
Formatted == [_format |-> "%2$s <- %1$s%n", count |-> count, pc |-> pc]
\* fails on the state where count = 2, which TLC prints with its variables and _ALIASEvalError
Failing == [ratio |-> 6 \div (2 - count), count |-> count]
\* no record, so TLC prints the variables
NotRecord == <<count, pc>>
\* a constant, which TLC reports on every state
Constant == [k |-> 1]
\* ENABLED on each state of the trace
Enabled == [count |-> count, canDrop |-> ENABLED Drop]
\* what the display reads from the completed search
Distinct == [count |-> count, distinct |-> TLCGet("distinct")]
====
