---- MODULE LiveBoxOrder ----
\* [A]_v inside a temporal formula is A \/ UNCHANGED v, as TLC evaluates it (Tool.java eval,
\* OPCODE_sa): A first, on every edge of the graph a stuttering one included, and v only where
\* A is false. Compared first, v left A unevaluated on a step that keeps v, so g[4], g[9] and
\* the LET's g[x + 5] raised no error; and where A holds, TLC never evaluates v
EXTENDS Naturals
VARIABLES x, y
vars == <<x, y>>
g == [i \in 0..3 |-> i]
Init == x = 0 /\ y = 0
Inc == x < 3 /\ x' = x + 1 /\ UNCHANGED y
IncSpec == Init /\ [][Inc]_vars

\* g[4] on the stuttering step at x = 3, where x' = x + 1 is FALSE
Stutter == <>[][x' = x + 1 \/ g[x + 1] = 0]_vars
\* the same where the step keeps x
Same == <>[][x' # x \/ g[x + 1] = 0]_vars
\* g[9] wherever the step does not increment x, the first stuttering step included
Const == <>[][x' = x + 1 \/ g[9] = 0]_vars
\* a LET's g[x + 5], read only by the second disjunct
Let == <>[][LET z == g[x + 5] IN x' = x + 1 \/ z = 0]_vars
\* A holds on every step, so v, whose g[x + 1] fails at x = 3, is never evaluated
sub == g[x + 1]
Sub == <>[][x' >= 0]_sub
====
