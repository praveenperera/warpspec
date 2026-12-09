---- MODULE RecursiveOps ----
EXTENDS Naturals
RECURSIVE Fact(_), Even(_), Odd(_)
Fact(n) == IF n = 0 THEN 1 ELSE n * Fact(n - 1)
Even(n) == IF n = 0 THEN TRUE ELSE Odd(n - 1)
Odd(n) == IF n = 0 THEN FALSE ELSE Even(n - 1)
f[n \in Nat] == IF n = 0 THEN 0 ELSE f[n - 1] + 1
g[a, b \in Nat, <<c, d>> \in Nat \X Nat] == a + b + c + d
H == g[1, 2, <<3, 4>>]
L == LET RECURSIVE Sum(_)
         Sum(S) == IF S = {} THEN 0 ELSE LET x == CHOOSE y \in S : TRUE IN x + Sum(S \ {x})
     IN Sum({1, 2})
====
