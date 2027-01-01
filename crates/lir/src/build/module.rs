//! [`ModuleBuilder`] and [`LiveBuilder`], which own a module's constants, signatures and
//! functions until [`ModuleBuilder::finish`] checks them

use std::collections::{BTreeMap, HashMap, HashSet};

use super::error::{BuildError, BuildResult};
use super::flow::func_has_sink_pruned;
use super::function::FnBuilder;
use super::metadata::{
    const_val_matches_ty, runner_metadata, validate_live_hooks, validate_meta_consts,
};
use super::names::{is_non_live_model_hook, is_reserved_meta_item, is_valid_ident};
use super::owner::alloc_mod_id;
use super::staged::ConstRef;
use crate::budget::NodeBudget;
use crate::ir::{
    Block, Const, ConstVal, ExprKind, Func, Int, Intern, Live, Liveness, Meta, Module, Pass,
    PrunedTrace, SinkCall, Table, Ty,
};
use crate::meta;
use crate::meta::ModelMeta;
use crate::walk::{Node, Walk};

#[derive(Clone, Debug, PartialEq)]
pub(super) struct FuncSig {
    pub(super) params: Vec<(Pass, Ty)>,
    pub(super) ret: Ty,
    pub(super) sink: bool,
}

/// Typed builder for constructing a complete [`Module`] and its [`ModelMeta`].
#[derive(Debug)]
pub struct ModuleBuilder {
    budget: NodeBudget,
    mod_id: u64,
    consts: Vec<Const>,
    const_tys: HashMap<String, Ty>,
    funcs: Vec<Func>,
    func_sigs: HashMap<String, FuncSig>,
    defined_funcs: HashSet<String>,
    live_funcs: HashSet<String>,
    meta: Meta,
    live: Liveness,
    pruned_trace: Option<Result<PrunedTrace, String>>,
    intern: Option<Intern>,
}

impl Clone for ModuleBuilder {
    fn clone(&self) -> Self {
        Self {
            mod_id: alloc_mod_id(),
            budget: self.budget,
            consts: self.consts.clone(),
            const_tys: self.const_tys.clone(),
            funcs: self.funcs.clone(),
            func_sigs: self.func_sigs.clone(),
            defined_funcs: self.defined_funcs.clone(),
            live_funcs: self.live_funcs.clone(),
            meta: self.meta.clone(),
            live: self.live.clone(),
            pruned_trace: self.pruned_trace.clone(),
            intern: self.intern.clone(),
        }
    }
}

impl Default for ModuleBuilder {
    fn default() -> Self {
        Self::new()
    }
}

impl ModuleBuilder {
    /// Continue an expansion that has already charged earlier compiler work
    pub fn with_budget(budget: NodeBudget) -> Self {
        Self {
            budget,
            ..Self::new()
        }
    }

    /// Work charged through the last statement of this module
    pub fn budget(&self) -> NodeBudget {
        self.budget
    }

    /// Creates an empty module builder with default [`Meta`] (using `warpspec_abi`'s standard
    /// invariant code flags).
    pub fn new() -> Self {
        let meta = Meta {
            inv_eval_error: warpspec_abi::INV_EVAL_ERROR,
            inv_overflow: warpspec_abi::INV_OVERFLOW,
            ..Meta::default()
        };
        Self {
            mod_id: alloc_mod_id(),
            budget: NodeBudget::default(),
            consts: Vec::new(),
            const_tys: HashMap::new(),
            funcs: Vec::new(),
            func_sigs: HashMap::new(),
            defined_funcs: HashSet::new(),
            live_funcs: HashSet::new(),
            meta,
            live: Liveness::Off,
            pruned_trace: None,
            intern: None,
        }
    }

    /// Returns a mutable reference to the module's [`Meta`].
    pub fn meta_mut(&mut self) -> &mut Meta {
        &mut self.meta
    }

    /// Returns a shared reference to the module's [`Meta`].
    pub fn meta(&self) -> &Meta {
        &self.meta
    }

    /// Configures state width in 64-bit words and initial states.
    pub fn set_init(&mut self, words: u64, init: Vec<u64>, init_generated: u64) -> &mut Self {
        self.meta.words = words;
        self.meta.init = init;
        self.meta.init_generated = init_generated;
        self
    }

    /// Sets `check_deadlock` on metadata.
    pub fn set_check_deadlock(&mut self, check: bool) -> &mut Self {
        self.meta.check_deadlock = check;
        self
    }

    /// Sets invariant names and `inv_one_code` on metadata.
    pub fn set_invariants(&mut self, names: Vec<String>, one_code: bool) -> &mut Self {
        self.meta.invariant_names = names;
        self.meta.inv_one_code = one_code;
        self
    }

    /// Bind the executable to the check tables and ordered action map used at lowering
    pub fn add_runner_metadata(&mut self) -> BuildResult<()> {
        for c in runner_metadata(&self.meta) {
            self.add_const(c.name, c.ty, c.value)?;
        }
        Ok(())
    }

    /// Sets liveness state ([`Liveness::Off`], [`Liveness::Lowered`], or [`Liveness::Unsupported`]).
    pub fn set_liveness(&mut self, live: Liveness) -> &mut Self {
        self.live_funcs.clear();
        if let Liveness::Lowered(l) = &live {
            for f in &l.funcs {
                self.live_funcs.insert(f.name.clone());
            }
        }
        self.live = live;
        self
    }

    /// Sets the interned-value arena seed metadata.
    pub fn set_intern(&mut self, intern: Intern) -> &mut Self {
        self.intern = Some(intern);
        self
    }

    /// Sets the pruned-state trace decoders.
    pub fn set_pruned_trace(&mut self, trace: Result<PrunedTrace, String>) -> &mut Self {
        self.pruned_trace = Some(trace);
        self
    }

    /// Adds a typed module constant or static lookup table, validating its value against `ty`.
    pub fn add_const(
        &mut self,
        name: impl Into<String>,
        ty: Ty,
        value: ConstVal,
    ) -> BuildResult<ConstRef> {
        let name = name.into();
        if !is_valid_ident(&name) {
            return Err(BuildError::InvalidIdent(name));
        }
        if self.const_tys.contains_key(&name) || self.func_sigs.contains_key(&name) {
            return Err(BuildError::DuplicateConst(name));
        }
        if !const_val_matches_ty(&value, &ty) {
            return Err(BuildError::InvalidConstVal { name, ty });
        }
        self.const_tys.insert(name.clone(), ty.clone());
        self.consts.push(Const {
            name: name.clone(),
            ty: ty.clone(),
            value,
        });
        Ok(ConstRef {
            mod_id: self.mod_id,
            name,
            ty,
        })
    }

    pub fn add_bool_const(&mut self, name: impl Into<String>, v: bool) -> BuildResult<ConstRef> {
        self.add_const(name, Ty::Bool, ConstVal::Bool(v))
    }

    pub fn add_int_const(
        &mut self,
        name: impl Into<String>,
        ty: Int,
        v: i128,
    ) -> BuildResult<ConstRef> {
        if ty.wrap(v) != v {
            return Err(BuildError::IntOutOfRange { ty, value: v });
        }
        self.add_const(name, Ty::Int(ty), ConstVal::Int(v))
    }

    pub fn add_u32_const(&mut self, name: impl Into<String>, v: u32) -> BuildResult<ConstRef> {
        self.add_int_const(name, Int::U32, i128::from(v))
    }

    pub fn add_u64_const(&mut self, name: impl Into<String>, v: u64) -> BuildResult<ConstRef> {
        self.add_int_const(name, Int::U64, i128::from(v))
    }

    pub fn add_i64_const(&mut self, name: impl Into<String>, v: i64) -> BuildResult<ConstRef> {
        self.add_int_const(name, Int::I64, i128::from(v))
    }

    /// Adds a static `[u64; N]` lookup table constant.
    pub fn add_u64_table(
        &mut self,
        name: impl Into<String>,
        values: &[u64],
    ) -> BuildResult<ConstRef> {
        let ty = Ty::Array(Box::new(Ty::Int(Int::U64)), values.len() as u64);
        let val = ConstVal::Array(
            values
                .iter()
                .map(|&v| ConstVal::Int(i128::from(v)))
                .collect(),
        );
        self.add_const(name, ty, val)
    }

    /// Adds a static `[u32; N]` lookup table constant.
    pub fn add_u32_table(
        &mut self,
        name: impl Into<String>,
        values: &[u32],
    ) -> BuildResult<ConstRef> {
        let ty = Ty::Array(Box::new(Ty::Int(Int::U32)), values.len() as u64);
        let val = ConstVal::Array(
            values
                .iter()
                .map(|&v| ConstVal::Int(i128::from(v)))
                .collect(),
        );
        self.add_const(name, ty, val)
    }

    /// Adds a static `[i64; N]` lookup table constant.
    pub fn add_i64_table(
        &mut self,
        name: impl Into<String>,
        values: &[i64],
    ) -> BuildResult<ConstRef> {
        let ty = Ty::Array(Box::new(Ty::Int(Int::I64)), values.len() as u64);
        let val = ConstVal::Array(
            values
                .iter()
                .map(|&v| ConstVal::Int(i128::from(v)))
                .collect(),
        );
        self.add_const(name, ty, val)
    }

    /// Adds the standard `warpspec_abi` model outcome, fault, invariant, pruned, and site
    /// constants directly from `warpspec_abi`.
    pub fn add_abi_model_consts(&mut self) -> BuildResult<()> {
        for (name, val) in [
            ("BUILT", warpspec_abi::BUILT),
            ("CONSTRAINED", warpspec_abi::CONSTRAINED),
            ("DISABLED", warpspec_abi::DISABLED),
            ("OVERFLOW", warpspec_abi::OVERFLOW),
            ("FAULT_OVERFLOW", warpspec_abi::FAULT_OVERFLOW),
            ("FAULT_EVAL", warpspec_abi::FAULT_EVAL),
            ("FAULT_ASSERT", warpspec_abi::FAULT_ASSERT),
            ("FAULT_CONSTRAINT", warpspec_abi::FAULT_CONSTRAINT),
            (
                "FAULT_ACTION_CONSTRAINT",
                warpspec_abi::FAULT_ACTION_CONSTRAINT,
            ),
            ("FAULT_PRUNING", warpspec_abi::FAULT_PRUNING),
            ("FAULT_MODULE", warpspec_abi::FAULT_MODULE),
            ("FAULT_UNDEFINED", warpspec_abi::FAULT_UNDEFINED),
            ("FAULT_UNKNOWN", warpspec_abi::FAULT_UNKNOWN),
            ("FAULT_TRAP_SHIFT", warpspec_abi::FAULT_TRAP_SHIFT),
            ("FAULT_TRAP_MASK", warpspec_abi::FAULT_TRAP_MASK),
            ("INV_EVAL_ERROR", warpspec_abi::INV_EVAL_ERROR),
            ("INV_OVERFLOW", warpspec_abi::INV_OVERFLOW),
            ("INV_TRAP_SHIFT", warpspec_abi::INV_TRAP_SHIFT),
            ("INV_TRAP_MASK", warpspec_abi::INV_TRAP_MASK),
            ("PRUNED_PROPERTY", warpspec_abi::PRUNED_PROPERTY),
            ("PRUNED_TRUNCATED", warpspec_abi::PRUNED_TRUNCATED),
        ] {
            self.add_u32_const(name, val)?;
        }
        for (name, val) in [
            ("NO_SITE", warpspec_abi::NO_SITE),
            ("GENERATED_SITE", warpspec_abi::GENERATED_SITE),
            ("COMPOSED_SITE", warpspec_abi::COMPOSED_SITE),
            ("INCOMPLETE_SITE", warpspec_abi::INCOMPLETE_SITE),
            ("FORK_SITE", warpspec_abi::FORK_SITE),
            ("TRUNCATED_SITE", warpspec_abi::TRUNCATED_SITE),
        ] {
            self.add_u64_const(name, val)?;
        }
        Ok(())
    }

    /// Looks up a previously declared module constant.
    pub fn get_const(&self, name: &str) -> BuildResult<ConstRef> {
        let Some(ty) = self.const_tys.get(name) else {
            return Err(BuildError::UnknownConst(name.into()));
        };
        Ok(ConstRef {
            mod_id: self.mod_id,
            name: name.into(),
            ty: ty.clone(),
        })
    }

    /// Forward-declares a function signature so other functions can call it before its body is
    /// defined.
    pub fn declare_func(
        &mut self,
        name: impl Into<String>,
        params: Vec<(Pass, Ty)>,
        ret: Ty,
        sink: bool,
    ) -> BuildResult<()> {
        let name = name.into();
        if !is_valid_ident(&name) || is_reserved_meta_item(&name) {
            return Err(BuildError::InvalidIdent(name));
        }
        if self.live_funcs.contains(&name) || self.const_tys.contains_key(&name) {
            return Err(BuildError::DuplicateFunc(name));
        }
        let sig = FuncSig { params, ret, sink };
        if let Some(existing) = self.func_sigs.get(&name) {
            if existing != &sig {
                return Err(BuildError::SignatureMismatch {
                    func: name,
                    detail: "re-declared with a different signature".into(),
                });
            }
            return Ok(());
        }
        self.func_sigs.insert(name, sig);
        Ok(())
    }

    /// Builds the trace decoder against the model's signatures without making it a search entry
    pub fn pruned_var(
        &mut self,
        build: impl FnOnce(&mut FnBuilder<'_>) -> BuildResult<()>,
    ) -> BuildResult<Func> {
        let mut f = FnBuilder::new(
            &mut self.budget,
            self.mod_id,
            self.meta.words,
            "pruned_var".into(),
            Ty::Unit,
            false,
            &self.const_tys,
            &self.func_sigs,
        )?;
        build(&mut f)?;
        f.finish()
    }

    /// Defines a function using a closure that receives a [`FnBuilder`].
    pub fn func<F>(
        &mut self,
        name: impl Into<String>,
        ret: Ty,
        sink: bool,
        build: F,
    ) -> BuildResult<()>
    where
        F: FnOnce(&mut FnBuilder<'_>) -> BuildResult<()>,
    {
        let name = name.into();
        if !is_valid_ident(&name) || is_reserved_meta_item(&name) {
            return Err(BuildError::InvalidIdent(name));
        }
        if self.defined_funcs.contains(&name)
            || self.live_funcs.contains(&name)
            || self.const_tys.contains_key(&name)
        {
            return Err(BuildError::DuplicateFunc(name));
        }
        let mut fb = FnBuilder::new(
            &mut self.budget,
            self.mod_id,
            self.meta.words,
            name.clone(),
            ret,
            sink,
            &self.const_tys,
            &self.func_sigs,
        )?;
        build(&mut fb)?;
        let func = fb.finish()?;
        let sig = FuncSig {
            params: func
                .params
                .iter()
                .map(|p| (p.pass, func.locals[p.local.0 as usize].ty.clone()))
                .collect(),
            ret: func.ret.clone(),
            sink: func.sink,
        };
        if let Some(declared) = self.func_sigs.get(&name)
            && declared != &sig
        {
            return Err(BuildError::SignatureMismatch {
                func: name,
                detail: "definition does not match prior forward declaration".into(),
            });
        }
        self.func_sigs.insert(name.clone(), sig);
        self.defined_funcs.insert(name);
        self.funcs.push(func);
        Ok(())
    }

    /// Builds a [`Live`] liveness sub-module using [`FnBuilder`]s that can reference all
    /// constants and helper functions already declared on this [`ModuleBuilder`].
    pub fn build_live<F>(
        &mut self,
        state_atoms: u64,
        step_atoms: u64,
        tables: BTreeMap<String, Table>,
        build: F,
    ) -> BuildResult<()>
    where
        F: FnOnce(&mut LiveBuilder<'_>) -> BuildResult<()>,
    {
        let mut lb = LiveBuilder {
            budget: &mut self.budget,
            mod_id: self.mod_id,
            const_tys: &self.const_tys,
            func_sigs: self.func_sigs.clone(),
            defined_live: HashSet::new(),
            mapped_live: HashSet::new(),
            funcs: Vec::new(),
        };
        build(&mut lb)?;
        let live = Live {
            state_atoms,
            step_atoms,
            funcs: lb.funcs,
            tables,
        };
        live.meta().map_err(BuildError::InvalidLiveness)?;
        validate_live_hooks(&live, self.meta.words)?;
        self.live_funcs = lb.defined_live;
        self.live = Liveness::Lowered(live);
        Ok(())
    }

    /// Validates that every forward-declared function was defined, no liveness function
    /// collides with any safety function, and explicit metadata constants agree with `Meta`,
    /// then returns the built [`Module`].
    pub fn finish(self) -> BuildResult<Module> {
        for name in self.func_sigs.keys() {
            if !self.defined_funcs.contains(name) {
                return Err(BuildError::UndefinedFunc(name.clone()));
            }
        }
        if let Liveness::Lowered(live) = &self.live {
            let mut seen = self.defined_funcs.clone();
            for f in &live.funcs {
                if !seen.insert(f.name.clone()) {
                    return Err(BuildError::DuplicateFunc(f.name.clone()));
                }
            }
            validate_live_hooks(live, self.meta.words)?;
        }
        if let Err((name, ty)) = validate_meta_consts(&self.consts, &self.meta) {
            return Err(BuildError::InvalidConstVal { name, ty });
        }
        if self.meta.pruned_lowered && !self.meta.pruned_checks {
            return Err(BuildError::InvalidMeta(
                "meta.pruned_lowered is true while meta.pruned_checks is false".into(),
            ));
        }
        let any_pruned_slot = self.funcs.iter().any(|f| {
            f.name == "pruned"
                || f.name
                    .strip_prefix("pruned_")
                    .is_some_and(|k| !k.is_empty() && k.bytes().all(|b| b.is_ascii_digit()))
        });
        if (!self.meta.init_pruned.is_empty()
            || self.meta.pruned_property != 0
            || self.meta.pruned_truncated != 0
            || any_pruned_slot
            || self.funcs.iter().any(func_has_sink_pruned))
            && (!self.meta.pruned_checks || !self.meta.pruned_lowered)
        {
            return Err(BuildError::InvalidMeta(
                "meta sets init_pruned/pruned_property/pruned_truncated or contains pruned/pruned_<k>/sink.pruned(...) without pruned_checks && pruned_lowered"
                    .into(),
            ));
        }
        if self.meta.words > 0 {
            let w = usize::try_from(self.meta.words)
                .map_err(|_| BuildError::InvalidMeta("meta.words exceeds usize".into()))?;
            if !self.meta.init.len().is_multiple_of(w) {
                return Err(BuildError::InvalidMeta(format!(
                    "meta.init length {} is not a multiple of meta.words {}",
                    self.meta.init.len(),
                    self.meta.words
                )));
            }
            for f in &self.funcs {
                validate_sink_emit_width(&f.body, self.meta.words)?;
            }
            if let Liveness::Lowered(live) = &self.live {
                for f in &live.funcs {
                    validate_sink_emit_width(&f.body, self.meta.words)?;
                }
            }
            if let Some(Ok(pt)) = &self.pruned_trace {
                for f in &pt.funcs {
                    validate_sink_emit_width(&f.body, self.meta.words)?;
                }
            }
        } else if !self.meta.init.is_empty() {
            return Err(BuildError::InvalidMeta(
                "meta.init is non-empty while meta.words is 0".into(),
            ));
        }
        let m = &self.meta;
        meta::InitEvidence::parse(
            m.init.len() / (m.words as usize).max(1),
            (!m.init_at.is_empty()).then_some(&m.init_at),
            &m.init_pruned,
            warpspec_abi::PrunedCodes {
                property: m.pruned_property,
                truncated: m.pruned_truncated,
                eval_error: m.inv_eval_error,
                overflow: m.inv_overflow,
            },
            m.invariant_names.len(),
        )
        .map_err(|e| BuildError::InvalidMeta(e.to_string()))?;
        Ok(Module {
            consts: self.consts,
            funcs: self.funcs,
            meta: self.meta,
            live: self.live,
            pruned_trace: self.pruned_trace,
            intern: self.intern,
        })
    }

    /// Finishes the [`Module`], verifies it for a verdict run, and builds its [`ModelMeta`] for
    /// `name`
    pub fn finish_with_meta(
        self,
        name: &str,
    ) -> BuildResult<(crate::verify::VerifiedModule, ModelMeta)> {
        let module = crate::verify::verify(self.finish()?).map_err(BuildError::Unverified)?;
        let liveness = module.checked().liveness().cloned();
        let model_meta = ModelMeta::new(name, &module, liveness);
        Ok((module, model_meta))
    }
}

/// Builder for a module's liveness atom functions (`live_state`, `live_step`, etc.).
pub struct LiveBuilder<'m> {
    budget: &'m mut NodeBudget,
    mod_id: u64,
    const_tys: &'m HashMap<String, Ty>,
    func_sigs: HashMap<String, FuncSig>,
    defined_live: HashSet<String>,
    /// Mapped `pub mod live` identifiers (`live_state` -> `state`, etc.) to prevent collisions.
    mapped_live: HashSet<String>,
    funcs: Vec<Func>,
}

impl LiveBuilder<'_> {
    pub fn func<F>(&mut self, name: impl Into<String>, ret: Ty, build: F) -> BuildResult<()>
    where
        F: FnOnce(&mut FnBuilder<'_>) -> BuildResult<()>,
    {
        let name = name.into();
        if !is_valid_ident(&name) {
            return Err(BuildError::InvalidIdent(name));
        }
        if matches!(
            name.as_str(),
            "state" | "step" | "init" | "step_fault" | "atom_fault" | "tableau"
        ) || is_non_live_model_hook(&name)
        {
            return Err(BuildError::InvalidIdent(name));
        }
        let mapped = match name.as_str() {
            "live_state" => "state",
            "live_step" => "step",
            "live_init" => "init",
            "live_step_fault" => "step_fault",
            "live_atom_fault" => "atom_fault",
            "live_tableau" => "tableau",
            other => other,
        };
        if self.defined_live.contains(&name)
            || self.func_sigs.contains_key(&name)
            || self.mapped_live.contains(mapped)
            || matches!(
                mapped,
                "ON" | "STATE_ATOMS"
                    | "STEP_ATOMS"
                    | "ATOM_NAMES"
                    | "FAIR"
                    | "INIT"
                    | "ACTION"
                    | "CHECKS"
                    | "SOLUTIONS"
                    | "TABLEAU_ATOMS"
                    | "SAFETY_SINKS"
            )
        {
            return Err(BuildError::DuplicateFunc(name));
        }
        let mut fb = FnBuilder::new(
            self.budget,
            self.mod_id,
            0,
            name.clone(),
            ret,
            false,
            self.const_tys,
            &self.func_sigs,
        )?;
        build(&mut fb)?;
        let func = fb.finish()?;
        let sig = FuncSig {
            params: func
                .params
                .iter()
                .map(|p| (p.pass, func.locals[p.local.0 as usize].ty.clone()))
                .collect(),
            ret: func.ret.clone(),
            sink: false,
        };
        self.func_sigs.insert(name.clone(), sig);
        self.mapped_live.insert(mapped.to_string());
        self.defined_live.insert(name);
        self.funcs.push(func);
        Ok(())
    }
}

pub(super) fn validate_sink_emit_width(b: &Block, words: u64) -> BuildResult<()> {
    Node::Block(b).try_visit(Walk::All, &mut |node| {
        if let Node::Expr(e) = node
            && let ExprKind::Sink(SinkCall::Emit(s)) = &e.kind
            && !matches!(s.ty.array(), Some((Ty::Int(Int::U64), n)) if n == words)
        {
            return Err(BuildError::TypeMismatch {
                context: "sink.emit",
                expected: format!("[u64; {words}]"),
                found: s.ty.clone(),
            });
        }
        Ok(())
    })
}
