---- MODULE LiveStepEval ----
\* A liveness step atom evaluates A on the step as TLC's liveness does (LNAction.eval, and
\* Tool.isValid for a PROPERTY's [][A]_v): as an expression, left to right, stopping at the
\* first conjunct, disjunct or witness that decides it, so an error past that point is never
\* raised. Staged as Next's forks, each fork raised its own errors. f[3] and f[4] are outside
\* f's domain, and msgs is a bitset of [id : {1, 2}, sv : 0..3]
EXTENDS Naturals
VARIABLES msgs, x, y
vars == <<msgs, x, y>>
TypeOK == /\ msgs \subseteq [id : {1, 2}, sv : 0..3]
          /\ x \in 0..2
          /\ y \in 0..1
f == [i \in 0..2 |-> i]

Init == msgs = {[id |-> 1, sv |-> 1], [id |-> 2, sv |-> 3]} /\ x = 0 /\ y = 0
Inc == x < 2 /\ x' = x + 1 /\ UNCHANGED <<msgs, y>>
Flip == x < 2 /\ x' = x + 1 /\ y' = 1 - y /\ UNCHANGED msgs
Jump == x = 0 /\ x' = 2 /\ y' = 1 /\ UNCHANGED msgs

\* TRUE at its first disjunct, as Inc keeps y at 0
OrB == x' = x + 1 /\ (y = 0 \/ f[y + 3] >= 0) /\ UNCHANGED <<msgs, y>>
\* TRUE at its first member, [id |-> 1, sv |-> 1]
ExistsB == x' = x + 1 /\ (\E n \in msgs : n.sv = 1 \/ f[n.sv] >= 0) /\ UNCHANGED <<msgs, y>>
\* FALSE at its first member, so B is never enabled and Reach fails
ForallB == x' = x + 1 /\ (\A n \in msgs : n.sv # 1 /\ f[n.sv] >= 0) /\ UNCHANGED <<msgs, y>>
\* on Flip's step from y = 1 the first disjunct holds and then y' = 1 is FALSE, which ends
\* TLC's evaluation; as forks, the second disjunct's f[y + 3] was evaluated too
ForkB == x < 2 /\ (x' = x + 1 \/ f[y + 3] >= 0) /\ y' = 1 /\ UNCHANGED msgs

OrSpec == Init /\ [][Inc]_vars /\ WF_vars(OrB)
ExistsSpec == Init /\ [][Inc]_vars /\ WF_vars(ExistsB)
ForallSpec == Init /\ [][Inc]_vars /\ WF_vars(ForallB)
ForkSpec == Init /\ [][Flip]_vars /\ WF_vars(ForkB)
\* Jump's step fails x' = x + 1, so TLC evaluates f[y + 3] and raises its error
JumpSpec == Init /\ [][Jump]_vars /\ WF_vars(ForkB)
IncSpec == Init /\ [][Inc]_vars

Reach == <>(x = 2)
\* checked on each of Inc's transitions as OrB \/ UNCHANGED vars, OrB first
Steps == [][OrB]_vars
\* [A]_v on a step: A first, whose x' = x ends it before the disjunction
Settles == <>[][x' = x /\ (y = 0 \/ f[y + 3] >= 0)]_vars
====
