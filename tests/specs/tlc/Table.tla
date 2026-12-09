---- MODULE Table ----
\* An operator constant given by a table in the cfg, `F(a, b) = v`, as TLC reads it
EXTENDS Naturals
CONSTANT F(_, _)
VARIABLE x
Init == x = F(1, 2)
Next == x' = F(2, x)
Values == x \in {7, 9}
\* what `F <- G` puts in place of the table
G(a, b) == 9
====
