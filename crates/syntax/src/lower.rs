//! The desugared expression tree every engine evaluates, lowered from the syntax tree
//!
//! [`ast`] keeps every construct SANY's parser distinguishes, with ranges. An
//! engine wants less: one node per evaluation rule, names as strings `warpspec-sema`
//! resolves, and operator symbols in one spelling. [`lower`] turns a parsed [`ast::Module`]
//! into that form:
//!
//! - parentheses and labels disappear; bulleted and infix `/\` and `\/` become [`Ast::And`]
//!   and [`Ast::Or`], a bulleted list one node with every item and an infix chain nested
//!   to the left with two items per node, as SANY builds it
//! - a bound `x, y \in S` becomes one [`Bound`] per name, each with its own copy of `S`
//! - operator symbols take one spelling ([`spelling`]): `#` for `/=` and `≠`, `<=` for
//!   `=<` and `\leq`, `>=` for `\geq`, `<=>` for `\equiv`, `\cup`, `\cap` and `\X` for their
//!   synonyms; any other symbol keeps SANY's canonical spelling, such as `\cdot` or `|`
//! - `-e` is [`Ast::Neg`], `~e` is [`Ast::Not`], `e'` is [`Ast::Prime`], `UNCHANGED e` is
//!   [`Ast::Unchanged`], `SUBSET`, `UNION` and `DOMAIN` are [`Ast::Prefix`]
//! - [`Ast::Bin`] and [`Ast::Neg`] are TLA+'s and the standard modules' operators; applying a
//!   symbol the module binds itself (a definition, a constant, an operator parameter or a LET
//!   definition, here or in a module enclosing it) is [`Ast::Apply`] of the symbol, as
//!   [`resolve_symbols`] describes, and a postfix operator is always [`Ast::Apply`]
//! - temporal forms are [`Ast::Temporal`]: `[]` and `<>` with one operand, `~>` with two,
//!   `ENABLED` with one, `WF` and `SF` with the subscript then the action, `<<>>_` with the
//!   action then the subscript, and `\AA` and `\EE` with one [`Ast::Lambda`] binding their
//!   names; `[A]_v` is [`Ast::BoxAction`]
//! - a qualified name `I!J!Op` is one name with its parts joined by `!`, and the arguments of
//!   every part are passed in order, so `P(a)!Op(b)` is `Apply("P!Op", [a, b])`; a
//!   subexpression selector such as `Q!(2)`, `Lbl!lab` or `D!2` is the same with `!(args)`
//!   spelled `@`, an application of the selection's definition (see [`lower_selecting`])
//! - an operator symbol passed as an argument, as in `F(+, S)`, is a [`Ast::Lambda`] over the
//!   parameters `$l` and `$r` (or `$l` alone for a prefix or postfix operator)
//! - a function definition `f[x \in S] == e` is the pair of definitions `f!app($arg)` and
//!   `f` described at [`lower`], so it can be applied one argument at a time
//! - `CHOOSE x : P` and the unbounded quantifiers range over the set [`UNBOUNDED`]; a decimal
//!   literal is an application of [`DECIMAL`] to its text; both are names no spec can write,
//!   so a model that evaluates them fails there rather than the whole module failing to lower
//!
//! The lowered tree is untyped. Name resolution, arity and level checking are
//! [`check_file`](crate::check_file)'s; run it first and lower only an accepted spec

mod from_ast;
mod instance;
mod name;
mod order;
pub mod pinst;
mod rename;
mod symbols;
mod tree;
mod walk;

pub use name::{Intrinsic, Name, Origin, QualifiedName, Site, SiteId};
pub use tree::{
    Assume, Ast, Bound, CopyOrigin, Decl, Def, Instance, InstanceRole, InternalRef, Module, PathEl,
};
pub use walk::{children, map_children};

use crate::ast;
use crate::diag::Diagnostic;

pub use from_ast::{
    AstStep, Selections, Step, ast_path, body_location, canonical_name, expr_range, expr_text,
    locate, node_text, selection_name, spelling,
};
pub use instance::{
    Expanded, alpha_rename_let_instance_shadows, alpha_rename_let_instance_shadows_ast,
    constant_arity, declared_params, expand, free_external_names, free_names_of,
    operator_substitute, passed_operator, strip_hygiene_suffix,
};
pub use rename::rename;
pub use symbols::{resolve_def_symbols, resolve_symbols};

/// The set an unbounded `CHOOSE x : P`, `\A x : P` or `\E x : P` ranges over; no TLA+ name
/// holds a `$`, so a spec cannot define it
pub const UNBOUNDED: &str = "$unbounded";

/// The operator a decimal literal `1.5` applies to its text `"1.5"`
pub const DECIMAL: &str = "$decimal";

/// The parameter of the operator `f!app` a recursive function definition becomes
pub const FUNCTION_ARG: &str = "$arg";

/// The suffix of the operator a recursive function definition `f[x \in S] == e` becomes:
/// `f!app`
pub const FUNCTION_APP: &str = "!app";

/// The suffix of the definition a named theorem's statement becomes: `THEOREM T == e` is the
/// definition `T!:` of `e`
pub const THEOREM_STATEMENT: &str = "!:";

/// Lowers a parsed module and the modules nested in it
///
/// A function definition `f[x \in S, y \in T] == e` becomes two definitions, so the function
/// can be applied one argument at a time, as TLC evaluates a recursive one: the operator
/// `f!app($arg)` ([`FUNCTION_APP`], [`FUNCTION_ARG`]), whose body is `CASE` over the argument
/// being in the domain, binding `x` and `y` to the parts of `$arg` in a LET around `e`, where,
/// when `e` mentions `f`, every application `f[a, b]` is `f!app(<<a, b>>)` and every other `f`
/// is the function itself; and `f == [x \in S, y \in T |-> f!app(<<x, y>>)]`
///
/// A subexpression selector is a definition of the selection, as [`lower_selecting`]
/// describes, defined for the selectors `module` itself writes
///
/// Fails only on a number too large for an `i64`, on an `INSTANCE ... WITH` or a
/// parameterized INSTANCE inside a LET, which module level, where the instance is brought,
/// cannot evaluate, and on two LET instances of one name that instantiate different modules
pub fn lower(module: &ast::Module) -> Result<Module, Diagnostic> {
    from_ast::module(module, &Selections::of(module)?)
}

/// Lowers a parsed module as [`lower`] does, defining the subexpression selections of
/// `selections` (those of every module lowered together, [`Selections::of`] each)
///
/// A selector such as `Lbl!lab(1)`, `Q!(2)` or `Ar!<<` is SANY's application of a LAMBDA over
/// the parameters the selection instantiates to the selector's arguments. Here that LAMBDA is
/// the definition [`selection_name`] names (`Lbl!lab`, `Q!@`, `Ar!<<`), whose parameters are
/// the selected-from definition's, then each bound name `!@` or `!(args)` instantiates, each
/// label's and the parameters of a LET definition the selection ends at, and whose body is
/// the selected subexpression inside the LETs it is in. The module or LET that defines the
/// selected-from definition defines it right after that definition, so the selector lowers
/// to an ordinary [`Ast::Apply`] or [`Ast::Ident`] of that name, an INSTANCE brings it as
/// `I!Lbl!lab` with its substitutions, and an operator argument `F(Q!@)` passes it
pub fn lower_selecting(
    module: &ast::Module,
    selections: &Selections,
) -> Result<Module, Diagnostic> {
    from_ast::module(module, selections)
}

/// The numeral a lowering error rejects for not fitting in an `i64`
pub fn too_big_numeral(d: &Diagnostic) -> Option<&str> {
    d.message
        .strip_prefix("the number ")?
        .strip_suffix(" does not fit in 64 bits")
}

/// Parses `src` with [`parse`](crate::parse) and lowers the module with [`lower`]
pub fn parse_module(name: &str, src: &str) -> Result<Module, Diagnostic> {
    lower(&crate::parse(name, src)?)
}
