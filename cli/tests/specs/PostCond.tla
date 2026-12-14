---- MODULE PostCond ----
\* POSTCONDITIONs reading what TLC counted and the counterexample it found
EXTENDS Naturals, FiniteSets, TLC, TLCExt

VARIABLE x

Init == x = 0
Inc == x < 3 /\ x' = x + 1
Reset == x = 3 /\ x' = 0
Next == Inc

Spec == Init /\ [][Next]_x /\ WF_x(Next)
Cycle == Init /\ [][Inc \/ Reset]_x /\ WF_x(Inc \/ Reset)

Low == x < 3
StaysLow == <>[](x = 0)

Counted == TLCGet("distinct") = 4 /\ TLCGet("generated") = 4
Deep == TLCGet("diameter") = 4 /\ TLCGet("level") = 0
Stats ==
    LET s == TLCGet("stats")
    IN  s.distinct = 4 /\ s.generated = 4 /\ s.diameter = 4 /\ s.queue = 0
NoCounterExample == CounterExample = [action |-> {}, state |-> {}]
Miscounted == TLCGet("distinct") = 5

\* the counterexample a violation leaves, as TLC gives it
Shown == PrintT(ToTrace(CounterExample))
At(l, b, e) ==
    [beginLine |-> l, beginColumn |-> b, endLine |-> l, endColumn |-> e, module |-> "PostCond"]
St(i) == <<i, [x |-> i - 1]>>
Step(i, j, a) == <<St(i), a, St(j)>>
Incs == {Step(i, i + 1, [name |-> "Inc", location |-> At(8, 8, 26)]) : i \in 1..3}
States == {St(i) : i \in 1..4}
Traced == CounterExample = [state |-> States, action |-> Incs]
Stuttered ==
    CounterExample =
        [state |-> States,
         action |-> Incs \cup {Step(4, 4, [name |-> "Inc", location |-> At(8, 8, 26)])}]
Cycled ==
    CounterExample =
        [state |-> States,
         action |-> Incs \cup {Step(4, 1, [name |-> "Reset", location |-> At(9, 10, 24)])}]

Shallow == TLCGet("diameter") = 0
Generated == TLCGet("generated") > 0
Constant == 1 + 1 = 2
ReadsState == x = 0
SimStats == TLCGet("stats").generated = 0
====
