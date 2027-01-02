---- MODULE CfgValuesForTlc ----
\* CfgValues for TLC, whose cfg parser reads no negative number and no tuple
EXTENDS CfgValues
LowValue == -2
PairValue == <<0, -1, <<>>>>
WeightValue(at) == CASE at = <<1, -1>> -> -3
====
