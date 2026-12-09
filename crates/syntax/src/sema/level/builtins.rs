//! SANY's `BuiltInOperators.Properties` level table and `OpDefNode.setBuiltInLevel`

use crate::sema::graph::DefLevels;

/// One row of SANY's table
pub(super) struct Entry {
    name: &'static str,
    /// `OpLevel`
    pub(super) op_level: i32,
    /// `ArgMaxLevels`
    max_levels: &'static [i32],
    /// `ArgWeights`
    weights: &'static [i32],
}

const fn entry(
    name: &'static str,
    op_level: i32,
    max_levels: &'static [i32],
    weights: &'static [i32],
) -> Entry {
    Entry {
        name,
        op_level,
        max_levels,
        weights,
    }
}

/// The rows that carry level data, in SANY's order; `.` and `\neg` have none there
const TABLE: &[Entry] = &[
    entry("STRING", 0, &[], &[]),
    entry("FALSE", 0, &[], &[]),
    entry("TRUE", 0, &[], &[]),
    entry("BOOLEAN", 0, &[], &[]),
    entry("=", 0, &[2, 2], &[1, 1]),
    entry("/=", 0, &[2, 2], &[1, 1]),
    entry("'", 2, &[1], &[0]),
    entry("\\lnot", 0, &[3], &[1]),
    entry("\\land", 0, &[3, 3], &[1, 1]),
    entry("\\lor", 0, &[3, 3], &[1, 1]),
    entry("\\equiv", 0, &[3, 3], &[1, 1]),
    entry("=>", 0, &[3, 3], &[1, 1]),
    entry("SUBSET", 0, &[2], &[1]),
    entry("UNION", 0, &[2], &[1]),
    entry("DOMAIN", 0, &[2], &[1]),
    entry("\\subseteq", 0, &[2, 2], &[1, 1]),
    entry("\\in", 0, &[2, 2], &[1, 1]),
    entry("\\notin", 0, &[2, 2], &[1, 1]),
    entry("\\", 0, &[2, 2], &[1, 1]),
    entry("\\intersect", 0, &[2, 2], &[1, 1]),
    entry("\\union", 0, &[2, 2], &[1, 1]),
    entry("\\times", 0, &[2, 2], &[1, 1]),
    entry("~>", 3, &[3, 3], &[0, 0]),
    entry("[]", 3, &[3], &[0]),
    entry("<>", 3, &[3], &[0]),
    entry("ENABLED", 1, &[2], &[0]),
    entry("UNCHANGED", 2, &[1], &[0]),
    entry("\\cdot", 2, &[2, 2], &[0, 0]),
    entry("-+->", 3, &[3, 3], &[0, 0]),
    entry("$AngleAct", 2, &[2, 1], &[0, 0]),
    entry("$BoundedChoose", 0, &[2], &[1]),
    entry("$BoundedExists", 0, &[3], &[1]),
    entry("$BoundedForall", 0, &[3], &[1]),
    entry("$CartesianProd", 0, &[2], &[1]),
    entry("$Case", 0, &[3], &[1]),
    entry("$ConjList", 0, &[3], &[1]),
    entry("$DisjList", 0, &[3], &[1]),
    entry("$Except", 0, &[2], &[1]),
    entry("$FcnApply", 0, &[2, 2], &[1, 1]),
    entry("$FcnConstructor", 0, &[3], &[1]),
    entry("$IfThenElse", 0, &[3, 3, 3], &[1, 1, 1]),
    entry("$NonRecursiveFcnSpec", 0, &[3], &[1]),
    entry("$Pair", 0, &[3, 3], &[1, 1]),
    entry("$RcdConstructor", 0, &[3], &[1]),
    entry("$RcdSelect", 0, &[2, 0], &[1, 1]),
    entry("$RecursiveFcnSpec", 0, &[3], &[1]),
    entry("$Seq", 0, &[2], &[1]),
    entry("$SetEnumerate", 0, &[2], &[1]),
    entry("$SetOfAll", 0, &[2], &[1]),
    entry("$SetOfFcns", 0, &[2], &[1]),
    entry("$SetOfRcds", 0, &[2], &[1]),
    entry("$SF", 3, &[1, 2], &[0, 0]),
    entry("$SquareAct", 2, &[2, 1], &[0, 0]),
    entry("$SubsetOf", 0, &[2], &[1]),
    entry("$TemporalExists", 3, &[3], &[0]),
    entry("$TemporalForall", 3, &[3], &[0]),
    entry("$TemporalWhile", 3, &[3, 3], &[0, 0]),
    entry("$Tuple", 0, &[2], &[1]),
    entry("$UnboundedChoose", 0, &[2], &[1]),
    entry("$UnboundedExists", 0, &[3], &[1]),
    entry("$UnboundedForall", 0, &[3], &[1]),
    entry("$WF", 3, &[1, 2], &[0, 0]),
    entry("$Nop", 0, &[3], &[1]),
    entry("$Qed", 0, &[], &[]),
    entry("$Pfcase", 0, &[3], &[1]),
    entry("$Have", 0, &[3], &[1]),
    entry("$Take", 0, &[3], &[1]),
    entry("$Pick", 0, &[3], &[1]),
    entry("$Witness", 0, &[2], &[1]),
    entry("$Suffices", 0, &[3], &[1]),
];

/// The table row of the built-in named `name`
pub(super) fn lookup(name: &str) -> Option<&'static Entry> {
    TABLE.iter().find(|entry| entry.name == name)
}

/// `setBuiltInLevel`: the `AnyDefNode` data of a built-in of arity `arity`
///
/// A built-in taking any number of arguments (arity -1) keeps one `maxLevels` and `weights`
/// entry, which the getters use for every argument
pub(super) fn def_levels(entry: &Entry, arity: i32) -> DefLevels {
    let (max_levels, weights) = if arity == -1 {
        (
            entry.max_levels.iter().take(1).copied().collect(),
            entry.weights.iter().take(1).copied().collect(),
        )
    } else {
        (entry.max_levels.to_vec(), entry.weights.to_vec())
    };
    let is_leibniz_arg: Vec<bool> = entry.weights.iter().map(|&w| w > 0).collect();
    DefLevels {
        max_levels,
        weights,
        min_max_level: Vec::new(),
        op_level_cond: Vec::new(),
        is_leibniz: is_leibniz_arg.iter().all(|&leibniz| leibniz),
        is_leibniz_arg,
    }
}
