---- MODULE EnabledUnassigned ----
\* ENABLED <<A>>_v of an action that leaves q and y, which v holds, unassigned: TLC compares v
\* once a branch of A has assigned, so at the first branch whose guards hold it fails with "the
\* action formula A appearing in a WF_v(A) or SF_v(A) operator does not specify the primed value
\* of the variable q". Next assigns them, so the search reaches every state. A branch with a
\* check of its own, which holds, fails there too rather than witnessing nothing
EXTENDS Naturals
VARIABLES q, s, x, y
vars == <<q, s, x, y>>
TypeOK == /\ q \in 0..1
          /\ s \subseteq 1..2
          /\ x \in 0..1
          /\ y \in 0..1
f == [i \in 0..1 |-> 1 - i]

Init == q = 0 /\ s = {1, 2} /\ x = 0 /\ y = 0
\* no check
Plain == x' = 1 - x /\ UNCHANGED s
\* f[x], a domain check that holds
Dom == x' = f[x] /\ UNCHANGED s
\* an \E over the runtime set s, which ENABLED searches with a loop
Loop == \E m \in s : x' = (IF m = 2 THEN f[x] ELSE x) /\ UNCHANGED s
\* no arm holds at x = 1, which is TLC's error there in any case
Case == CASE x = 0 -> x' = 1 /\ UNCHANGED s

PlainSpec == Init /\ [][Plain /\ UNCHANGED <<q, y>>]_vars /\ WF_vars(Plain)
DomSpec == Init /\ [][Dom /\ UNCHANGED <<q, y>>]_vars /\ WF_vars(Dom)
LoopSpec == Init /\ [][Loop /\ UNCHANGED <<q, y>>]_vars /\ WF_vars(Loop)
CaseSpec == Init /\ [][Dom /\ UNCHANGED <<q, y>>]_vars /\ WF_vars(Case /\ UNCHANGED <<q, y>>)

Flips == []<>(x = 1) /\ []<>(x = 0)
====
