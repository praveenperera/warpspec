---- MODULE SparseBitsetUnion ----
\* msgs is a bitset over the 301 records TypeOK lists. New, the record of n for each member
\* of sub, may be any of 301 * 14 records, more than a bitset holds, so it is a sparse set.
\* Next joins New to msgs in both operand orders until msgs holds 300 members. Stored into
\* msgs, the union is a bitset over msgs' universe, where a sparse union of both sets'
\* members would unroll per slot and stop the run past 260 members; Ops checks \cap and \
EXTENDS Naturals, FiniteSets

VARIABLES msgs, n, sub

TypeOK == /\ n \in 0..300
          /\ sub \subseteq 1..14
          /\ msgs \subseteq [a : 0..300, b : 1..1]

New == {[a |-> n, b |-> c] : c \in sub}

Init == msgs = {} /\ n = 0 /\ sub = {1}

Next == /\ n < 300
        /\ n' = n + 1
        /\ UNCHANGED sub
        /\ msgs' = IF n % 2 = 0 THEN msgs \cup New ELSE New \cup msgs

Ops == /\ (msgs \ New) \cap New = {}
       /\ msgs \cap New = {}
       /\ Cardinality(msgs) = n
====
