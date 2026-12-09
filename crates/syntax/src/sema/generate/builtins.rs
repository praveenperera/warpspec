//! The built-in operators of SANY's global context (`BuiltInOperators.Properties`)

/// Each built-in's name and arity, in SANY's order; -1 marks an operator that takes any
/// number of arguments
pub(super) const BUILTINS: &[(&str, i32)] = &[
    ("STRING", 0),
    ("FALSE", 0),
    ("TRUE", 0),
    ("BOOLEAN", 0),
    ("=", 2),
    ("/=", 2),
    (".", 2),
    ("'", 1),
    ("\\lnot", 1),
    ("\\neg", 1),
    ("\\land", 2),
    ("\\lor", 2),
    ("\\equiv", 2),
    ("=>", 2),
    ("SUBSET", 1),
    ("UNION", 1),
    ("DOMAIN", 1),
    ("\\subseteq", 2),
    ("\\in", 2),
    ("\\notin", 2),
    ("\\", 2),
    ("\\intersect", 2),
    ("\\union", 2),
    ("\\times", 2),
    ("~>", 2),
    ("[]", 1),
    ("<>", 1),
    ("ENABLED", 1),
    ("UNCHANGED", 1),
    ("\\cdot", 2),
    ("-+->", 2),
    ("$AngleAct", 2),
    ("$BoundedChoose", -1),
    ("$BoundedExists", -1),
    ("$BoundedForall", -1),
    ("$CartesianProd", -1),
    ("$Case", -1),
    ("$ConjList", -1),
    ("$DisjList", -1),
    ("$Except", -1),
    ("$FcnApply", 2),
    ("$FcnConstructor", -1),
    ("$IfThenElse", 3),
    ("$NonRecursiveFcnSpec", 1),
    ("$Pair", 2),
    ("$RcdConstructor", -1),
    ("$RcdSelect", 2),
    ("$RecursiveFcnSpec", 1),
    ("$Seq", -1),
    ("$SetEnumerate", -1),
    ("$SetOfAll", -1),
    ("$SetOfFcns", -1),
    ("$SetOfRcds", -1),
    ("$SF", 2),
    ("$SquareAct", 2),
    ("$SubsetOf", 1),
    ("$TemporalExists", 1),
    ("$TemporalForall", 1),
    ("$TemporalWhile", 2),
    ("$Tuple", -1),
    ("$UnboundedChoose", 1),
    ("$UnboundedExists", 1),
    ("$UnboundedForall", 1),
    ("$WF", 2),
    ("$Nop", 1),
    ("$Qed", 0),
    ("$Pfcase", 1),
    ("$Have", 1),
    ("$Take", 1),
    ("$Pick", 1),
    ("$Witness", -1),
    ("$Suffices", 1),
];

/// `ASTConstants`' names of the built-ins the generator applies directly
pub(super) mod op {
    pub const ANGLE_ACT: &str = "$AngleAct";
    pub const BOUNDED_CHOOSE: &str = "$BoundedChoose";
    pub const BOUNDED_EXISTS: &str = "$BoundedExists";
    pub const BOUNDED_FORALL: &str = "$BoundedForall";
    pub const CASE: &str = "$Case";
    pub const CARTESIAN_PROD: &str = "$CartesianProd";
    pub const CONJ_LIST: &str = "$ConjList";
    pub const DISJ_LIST: &str = "$DisjList";
    pub const EXCEPT: &str = "$Except";
    pub const FCN_APPLY: &str = "$FcnApply";
    pub const FCN_CONSTRUCTOR: &str = "$FcnConstructor";
    pub const IF_THEN_ELSE: &str = "$IfThenElse";
    pub const NON_RECURSIVE_FCN_SPEC: &str = "$NonRecursiveFcnSpec";
    pub const PAIR: &str = "$Pair";
    pub const RCD_CONSTRUCTOR: &str = "$RcdConstructor";
    pub const RCD_SELECT: &str = "$RcdSelect";
    pub const RECURSIVE_FCN_SPEC: &str = "$RecursiveFcnSpec";
    pub const SEQ: &str = "$Seq";
    pub const SQUARE_ACT: &str = "$SquareAct";
    pub const SET_ENUMERATE: &str = "$SetEnumerate";
    pub const SF: &str = "$SF";
    pub const SET_OF_ALL: &str = "$SetOfAll";
    pub const SET_OF_RCDS: &str = "$SetOfRcds";
    pub const SET_OF_FCNS: &str = "$SetOfFcns";
    pub const SUBSET_OF: &str = "$SubsetOf";
    pub const TUPLE: &str = "$Tuple";
    pub const TEMPORAL_EXISTS: &str = "$TemporalExists";
    pub const TEMPORAL_FORALL: &str = "$TemporalForall";
    pub const UNBOUNDED_CHOOSE: &str = "$UnboundedChoose";
    pub const UNBOUNDED_EXISTS: &str = "$UnboundedExists";
    pub const UNBOUNDED_FORALL: &str = "$UnboundedForall";
    pub const WF: &str = "$WF";
    pub const NOP: &str = "$Nop";
    pub const QED: &str = "$Qed";
    pub const PFCASE: &str = "$Pfcase";
    pub const HAVE: &str = "$Have";
    pub const TAKE: &str = "$Take";
    pub const PICK: &str = "$Pick";
    pub const WITNESS: &str = "$Witness";
    pub const SUFFICES: &str = "$Suffices";
}
