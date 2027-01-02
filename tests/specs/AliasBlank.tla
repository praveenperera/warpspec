---- MODULE AliasBlank ----
\* A counterexample printed through a _format that ends in two line breaks
EXTENDS Naturals
VARIABLE x

Init == x = 0
Next == x < 1 /\ x' = x + 1
Small == x < 1
Alias == [_format |-> "x=%2$s%n%n", x |-> x]
====
