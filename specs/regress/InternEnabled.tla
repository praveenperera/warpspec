---- MODULE InternEnabled ----
\* ENABLED <<A>>_v of an action A that assigns inside an \E over msgs, a set of sequences
\* listed from q, which is held as interned handles: a loop at run time searches msgs's
\* members, <<1>> and then <<2, 2>> in TLC's order, and compares v on each branch of each
\* member, as TLC compares it once the branch has assigned. A branch that leaves v unchanged
\* witnesses nothing and the search goes on past it. Compared after the loop, where A's primes
\* are unassigned, ENABLED was FALSE everywhere, so WF and SF of A held vacuously
EXTENDS Naturals, Sequences
VARIABLES q, x, y
vars == <<q, x, y>>
TypeOK == /\ q \in Seq(Seq(Nat))
          /\ x \in 0..1
          /\ y \in 0..1
msgs == {q[i] : i \in DOMAIN q}
f == [i \in 0..1 |-> i]

Init == q = <<<<1>>, <<2, 2>>>> /\ x = 0 /\ y = 0

\* stutters at <<1>>, the first member, and flips x at <<2, 2>>
Pick(m) == x' = (IF Len(m) = 2 THEN 1 - x ELSE x) /\ UNCHANGED <<q, y>>
\* stutters at every member, so ENABLED <<Idle>>_vars is FALSE
Idle(m) == x' = x /\ UNCHANGED <<q, y>>
\* the first disjunct stutters at every member
Either(m) == \/ UNCHANGED <<q, x, y>>
             \/ Len(m) = 2 /\ x' = 1 - x /\ UNCHANGED <<q, y>>
\* a disjunct before the \E that stutters
StayOrPick == UNCHANGED vars \/ \E m \in msgs : Pick(m)
\* sets x where y = 1, which Toggle keeps flipping, so only strong fairness forces it
Touch(m) == y = 1 /\ x = 0 /\ x' = 1 /\ UNCHANGED <<q, y>>
Toggle == x = 0 /\ y' = 1 - y /\ UNCHANGED <<q, x>>
\* an \E inside the \E, whose first witness n = m stutters; the other drops <<1>>, q's head
Merge(m) == \E n \in msgs : /\ Len(n) >= Len(m)
                            /\ q' = IF n = m THEN q ELSE Tail(q)
                            /\ UNCHANGED <<x, y>>
\* stutters at <<1>>, so TLC's search goes on to <<2, 2>>, where f[2] is outside f's domain
Bad(m) == x' = (IF Len(m) = 2 THEN f[2] ELSE x) /\ UNCHANGED <<q, y>>

PickNext == \E m \in msgs : Pick(m)
SomeSpec == Init /\ [][PickNext]_vars /\ WF_vars(\E m \in msgs : Pick(m))
NoneSpec == Init /\ [][PickNext]_vars /\ WF_vars(\E m \in msgs : Idle(m))
\* Next takes Pick, whose flips are Either's too: a Next that forks inside an \E over an interned
\* set is refused at generation
OrSpec == Init /\ [][PickNext]_vars /\ WF_vars(\E m \in msgs : Either(m))
StaySpec == Init /\ [][StayOrPick]_vars /\ WF_vars(StayOrPick)
TouchNext == Toggle \/ \E m \in msgs : Touch(m)
StrongSpec == Init /\ [][TouchNext]_vars /\ WF_vars(Toggle) /\ SF_vars(\E m \in msgs : Touch(m))
WeakSpec == Init /\ [][TouchNext]_vars /\ WF_vars(Toggle) /\ WF_vars(\E m \in msgs : Touch(m))
MergeNext == \E m \in msgs : Merge(m)
MergeSpec == Init /\ [][MergeNext]_vars /\ WF_vars(MergeNext)
MergeStrong == Init /\ [][MergeNext]_vars /\ SF_vars(MergeNext)
\* Next only stutters, so no step evaluates Bad, which only ENABLED searches
BadSpec == Init /\ [][\E m \in msgs : Idle(m)]_vars /\ WF_vars(\E m \in msgs : Bad(m))
\* leave y, which vars holds, unassigned: TLC compares v once a member's branch has assigned, so
\* its search fails at the first member, "does not specify the primed value of the variable y",
\* with Len(m)'s check or without one
Lazy(m) == x' = (IF Len(m) = 2 THEN 1 - x ELSE x) /\ UNCHANGED q
LazyPlain(m) == x' = 1 - x /\ UNCHANGED q
LazySpec == Init /\ [][PickNext]_vars /\ WF_vars(\E m \in msgs : Lazy(m))
LazyPlainSpec == Init /\ [][PickNext]_vars /\ WF_vars(\E m \in msgs : LazyPlain(m))

Flips == []<>(x = 1) /\ []<>(x = 0)
Touched == <>(x = 1)
Merged == <>(Len(q) = 1)

\* y is unassigned only at <<1>>, the first member, where x stays: TLC fails there, before it
\* reaches <<2, 2>>, which assigns every variable and flips x. A search that took the first
\* member's step as unchanged and moved on would find ENABLED TRUE and pass
LazyFirst(m) == IF Len(m) = 2 THEN x' = 1 - x /\ UNCHANGED <<q, y>> ELSE x' = x /\ UNCHANGED q
LazyFirstSpec == Init /\ [][PickNext]_vars /\ WF_vars(\E m \in msgs : LazyFirst(m))
====
