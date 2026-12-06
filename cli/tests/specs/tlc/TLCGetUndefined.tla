---- MODULE TLCGetUndefined ----
\* TLC computes a definition the cfg substitutes for a constant before its checker exists
EXTENDS TLC
diameter == TLCGet("diameter")
level == TLCGet("level")
spec == TLCGet("spec")
revision == TLCGet("revision")
CONSTANT A
ASSUME TRUE
====
