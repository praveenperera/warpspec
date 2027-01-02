---- MODULE GpuReportBlocked ----
\* Two reasons the GPU cannot check this model, in two categories the compiler refuses: a
\* sequence of functions whose keys are its earlier values, which no packed shape holds, so the
\* CPU keeps it as an interned handle, and a PrintT call Next makes for each state
EXTENDS Naturals, Sequences, TLC
CONSTANT P
VARIABLE q
Init == q = << >>
Next == /\ Len(q) < 2
        /\ \E p \in P : q' = Append(q, q :> p)
        /\ PrintT(Len(q))
TypeOK == Len(q) <= 2
====
