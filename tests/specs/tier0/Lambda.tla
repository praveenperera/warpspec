---- MODULE Lambda ----
\* LAMBDA as an argument to operators of higher order, a parameter applied through other
\* operators, a LAMBDA closing over a LET definition or a bound name, recursion over an
\* operator argument, and the operators TLC's standard modules take one. TLC: 3 distinct
\* states, 3 generated, depth 3
EXTENDS Naturals, Sequences, FiniteSets, TLC
VARIABLE x
Map(F(_), S) == {F(e) : e \in S}
Twice(F(_), v) == F(F(v))
Compose(F(_), G(_), v) == F(G(v))
Apply2(Op(_, _), a, b) == Op(a, b)
RECURSIVE FoldL(_, _, _)
FoldL(Op(_, _), acc, s) == IF s = <<>> THEN acc ELSE FoldL(Op, Op(acc, Head(s)), Tail(s))
Inc(v) == v + 1
Init == x = 0
\* an action that applies a LAMBDA to the current state
Next == x < 2 /\ x' = Twice(LAMBDA v : v + 1, x) - 1
Inv == /\ Map(LAMBDA v : v * x, {1, 2}) = {x, 2 * x}
       /\ Twice(Inc, x) = x + 2
       /\ Compose(LAMBDA v : v * 3, Inc, x) = 3 * (x + 1)
       /\ Apply2(+, x, 2) = x + 2
       /\ Apply2(LAMBDA a, b : a * 10 + b, x, 1) = x * 10 + 1
       /\ FoldL(LAMBDA a, b : a + b, 0, <<1, 2, x>>) = 3 + x
       /\ FoldL(LAMBDA a, b : Append(a, b * x), <<>>, <<1, 2>>) = <<x, 2 * x>>
       /\ LET k == x + 1 IN Twice(LAMBDA v : v + k, 0) = 2 * k
       /\ \A y \in {1, 2} : Map(LAMBDA v : v + y, {x}) = {x + y}
       /\ SelectSeq(<<1, 2, 3, x>>, LAMBDA e : e > 1) = SelectSeq(<<1, 2, 3, x>>, LAMBDA e : e >= 2)
       /\ Cardinality(Map(LAMBDA v : v % 2, 0..x + 3)) = 2
====
