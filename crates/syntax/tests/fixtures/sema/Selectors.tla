---- MODULE Selectors ----
EXTENDS Naturals
F(x) == /\ lab :: x + 1
        /\ \A y \in {1, 2} : inner(y) :: y < x
G == F(1)!lab
H == F(1)!lab!1
I == F(2)!2!(3)
J == F(1)!1
K == F(1)!<<
M == LET Q == 5 IN Q + 1
fn == [n \in {1, 2} |-> n]
R == [fn EXCEPT ![1] = @ + 1]
T == F(3)!2!(4)!<<
S == [[a |-> 1] EXCEPT !.a = @ + 1, !.a = 2]
====
