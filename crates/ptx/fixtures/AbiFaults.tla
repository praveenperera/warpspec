---- MODULE AbiFaults ----
\* Covers every warpspec-abi FaultKind class in one fixture for trace-kernel parity:
\* - x = 1: AssertFalse (FAULT_ASSERT)
\* - x = 2: EvalError (FAULT_EVAL)
\* - x = 3: ModuleError (FAULT_EVAL | FAULT_MODULE)
\* - x = 4: ConstraintError(AssertFalse) (FAULT_ASSERT | FAULT_CONSTRAINT)
\* - x = 5: ActionConstraintError(ModuleError) (FAULT_EVAL | FAULT_ACTION_CONSTRAINT | FAULT_MODULE)
\* - x = 6: EncodingLimit (FAULT_OVERFLOW)
EXTENDS Integers, TLC
VARIABLE x
Init == x \in 0..6
Step0 == x = 0 /\ x' = 1
DoAssert == x = 1 /\ Assert(FALSE, "boom") /\ x' = 1
DoEval == x = 2 /\ ([a |-> 1])["b"] = 1 /\ x' = 2
DoModule == x = 3 /\ (1 \div 0) = 0 /\ x' = 3
DoConstraint == x = 4 /\ x' = 7
DoActionConstraint == x = 5 /\ x' = 6
DoOverflow == x = 6 /\ x' = 100
Next ==
    \/ Step0
    \/ DoAssert
    \/ DoEval
    \/ DoModule
    \/ DoConstraint
    \/ DoActionConstraint
    \/ DoOverflow
C == IF x = 7 THEN Assert(FALSE, "c") ELSE TRUE
AC == IF x' = 6 THEN (1 \div (x - 5)) > 0 ELSE TRUE
====
