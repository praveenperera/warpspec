---- MODULE PossibleShow ----
\* what -postCondition PossibleShow!Named prints of the named registers
EXTENDS TLC
Named == PrintT(TLCGet("all:named"))
====
