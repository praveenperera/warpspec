---- MODULE InternActionRecords ----
\* A set of records over model values that SYMMETRY permutes, too wide for a bitset, held as
\* interned handles: receiving a message stores its fields at its own keys, through a nested
\* EXCEPT path and a CASE on its kind, as a message handler does
EXTENDS Naturals, TLC
CONSTANTS a, b
VARIABLES msgs, flushing, known
TypeOK == msgs \subseteq ([kind : {"flush"}, to : {a, b}, gen : 1..2]
                          \cup [kind : {"report"}, to : {a, b}, gen : 1..2, sv : 0..5000])
Init == /\ msgs = {[kind |-> "flush", to |-> a, gen |-> 1],
                   [kind |-> "report", to |-> b, gen |-> 2, sv |-> 7],
                   [kind |-> "report", to |-> a, gen |-> 2, sv |-> 1]}
        /\ flushing = [n \in {a, b} |-> [g \in 1..2 |-> FALSE]]
        /\ known = [n \in {a, b} |-> 0]
Next == \E m \in msgs :
          /\ msgs' = msgs \ {m}
          /\ CASE m.kind = "flush" -> /\ flushing' = [flushing EXCEPT ![m.to][m.gen] = TRUE]
                                      /\ UNCHANGED known
               [] m.kind = "report" -> /\ flushing' = [flushing EXCEPT ![m.to][m.gen] = m.sv > 2]
                                       /\ known' = [known EXCEPT ![m.to] = m.sv]
Perms == Permutations({a, b})
====
