---- MODULE ViewDeadlock ----
\* One initial state deadlocks while the other's successor has a view that fails to
\* evaluate, so the first level both deadlocks and fails the VIEW. TLC reports whichever
\* initial state it expands first: Src = 1 deadlocks at x = 0 first (exit 11), and with
\* Src = 0 the view fails first (exit 75)
EXTENDS Naturals

CONSTANT Src

VARIABLE x

Init == x \in {0, 1}

Next == x = Src /\ x' = 2

F == [i \in 0..1 |-> i]

View == F[x]
====
