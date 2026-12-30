---- MODULE GpuReportBlocked ----
\* Two reasons the GPU cannot check this model, in two categories the compiler refuses: a
\* sequence of functions with different domains, which no packed shape holds, so the CPU keeps
\* them as interned handles, and a PrintT call Next makes for each state
EXTENDS Naturals, Sequences, TLC
CONSTANT P
VARIABLE q
Init == q = << >>
Next == /\ Len(q) < 2
        /\ \E d \in SUBSET P : q' = Append(q, [p \in d |-> Len(q)])
        /\ PrintT(Len(q))
TypeOK == Len(q) <= 2
====
