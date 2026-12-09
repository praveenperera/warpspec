---- MODULE SymConst ----
\* An operator constant declared infix, prefix or postfix
EXTENDS Naturals
CONSTANT _ ** _, -. _, _ ^#
Sq(a) == a ** a
Neg(a) == -a
Hash(a) == a^#
====
