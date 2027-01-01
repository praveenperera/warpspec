//! [`FnBuilder`] and the locals, labels and scopes of the function being built

use std::collections::{HashMap, HashSet};
use std::marker::PhantomData;

use super::block::BlockBuilder;
use super::enclosing::{Enclosing, Frame};
use super::error::{BuildError, BuildResult};
use super::flow::block_diverges;
use super::module::FuncSig;
use super::names::sanitize_local_hint;
use super::owner::{IdOwner, ValOwner, alloc_fn_id};
use super::staged::{StagedArg, StagedLocal, StagedPlace, StagedVal};
use super::typed::{IrType, TypedLocal};
use crate::budget::NodeBudget;
use crate::ir::{
    Arg, Block, Expr, ExprKind, Func, Label, Local, LocalDecl, Param, Pass, Place, Stmt, Ty,
};
use crate::walk::{Node, Walk};

/// Shared function state (locals, labels, lexical scopes, signatures) borrowed by nested
/// [`BlockBuilder`]s.
pub(super) struct FnState<'m> {
    pub(super) budget: &'m mut NodeBudget,
    mod_id: u64,
    pub(super) state_words: u64,
    pub(super) fn_id: u64,
    name: String,
    params: Vec<Param>,
    pub(super) sink: bool,
    pub(super) ret: Ty,
    locals: Vec<LocalDecl>,
    /// Lexical scope ID in which each local slot was declared.
    local_scopes: Vec<u64>,
    used_names: HashSet<String>,
    suffixes: HashMap<String, u64>,
    enclosing: Enclosing,
    labels: u32,
    /// Expected exit value type for each label (`None` for statement blocks, `Some(ty)` for
    /// expression blocks).
    label_tys: Vec<Option<Ty>>,
    /// Set once [`FnBuilder::body`] is entered; prevents adding new parameters after body/self-calls.
    body_started: bool,
    /// Targets of `Stmt::LetRef` locals (`local.0 -> place`), used for call-argument borrow checks.
    ref_aliases: HashMap<u32, Place>,
    const_tys: &'m HashMap<String, Ty>,
    func_sigs: &'m HashMap<String, FuncSig>,
}

impl<'m> FnState<'m> {
    /// The block `body` builds inside `frame`, which is left however `body` ends
    pub(super) fn nested(
        &mut self,
        frame: Frame,
        body: impl FnOnce(&mut BlockBuilder<'_, 'm>) -> BuildResult<()>,
    ) -> BuildResult<Block> {
        let mut stmts = Vec::new();
        self.enclosing.enter(frame)?;
        let built = body(&mut BlockBuilder {
            state: self,
            stmts: &mut stmts,
        });
        self.enclosing.leave();
        built?;
        Ok(Block { stmts })
    }

    /// The blocks around the statement being built
    pub(super) fn enclosing(&self) -> &Enclosing {
        &self.enclosing
    }

    /// The value type an exit to `label` gives, none for a statement block
    pub(super) fn exit_ty(&self, label: Label) -> BuildResult<Option<&Ty>> {
        if self.enclosing.innermost_label() != Some(label) {
            return Err(BuildError::InvalidLabel(label));
        }
        self.label_tys
            .get(label.0 as usize)
            .map(Option::as_ref)
            .ok_or(BuildError::InvalidLabel(label))
    }

    pub(super) fn local_ty(&self, local: Local) -> &Ty {
        &self.locals[local.0 as usize].ty
    }

    /// Records that the reference `local` names `place`, for the borrow check of a call
    pub(super) fn alias(&mut self, local: Local, place: Place) {
        self.ref_aliases.insert(local.0, place);
    }

    pub(super) fn check_local_in_scope(&self, local: Local) -> BuildResult<()> {
        let idx = local.0 as usize;
        let Some(&scope_id) = self.local_scopes.get(idx) else {
            return Err(BuildError::ForeignLocal(format!("local {}", local.0)));
        };
        if !self.enclosing.sees(scope_id) {
            let name = self
                .locals
                .get(idx)
                .map_or_else(|| format!("local {}", local.0), |d| d.name.clone());
            return Err(BuildError::OutOfScopeLocal(name));
        }
        Ok(())
    }

    fn check_owner(&self, owner: ValOwner, local_ctx: &str) -> BuildResult<()> {
        match owner.fn_id {
            IdOwner::None => {}
            IdOwner::Id(id) if id == self.fn_id => {}
            IdOwner::Id(_) | IdOwner::Conflict => {
                return Err(BuildError::ForeignLocal(local_ctx.into()));
            }
        }
        match owner.mod_id {
            IdOwner::None => {}
            IdOwner::Id(id) if id == self.mod_id => {}
            IdOwner::Id(_) | IdOwner::Conflict => {
                return Err(BuildError::ForeignConst(local_ctx.into()));
            }
        }
        Ok(())
    }

    pub(super) fn check_expr(&self, expr: &Expr, owner: ValOwner) -> BuildResult<()> {
        self.check_owner(owner, "<expr>")?;
        let mut bound = HashSet::new();
        self.check_scopes(Node::Expr(expr), &mut bound)
    }

    fn check_scopes(&self, node: Node<'_>, bound: &mut HashSet<u32>) -> BuildResult<()> {
        match node {
            Node::Block(block) => {
                let mut added = Vec::new();
                for s in &block.stmts {
                    self.check_scopes(Node::Stmt(s), bound)?;
                    if let Stmt::Let { local, .. } | Stmt::LetRef { local, .. } = s
                        && bound.insert(local.0)
                    {
                        added.push(local.0);
                    }
                }
                for id in added {
                    bound.remove(&id);
                }
                return Ok(());
            }
            Node::Place(place, _) => return self.check_place_scopes(place, bound),
            Node::Expr(expr) => {
                if let ExprKind::Local(l) = expr.kind
                    && !bound.contains(&l.0)
                {
                    return self.check_local_in_scope(l);
                }
                if let ExprKind::Const(name) = &expr.kind {
                    let Some(expected_ty) = self.const_tys.get(name) else {
                        return Err(BuildError::UnknownConst(name.clone()));
                    };
                    if expected_ty != &expr.ty {
                        return Err(BuildError::TypeMismatch {
                            context: "constant reference",
                            expected: format!("{expected_ty:?}"),
                            found: expr.ty.clone(),
                        });
                    }
                }
            }
            Node::Stmt(_) => {}
        }
        node.children(Walk::All, |child| self.check_scopes(child, bound))
    }

    fn check_place_scopes(&self, place: &Place, bound: &mut HashSet<u32>) -> BuildResult<()> {
        let local = place.root();
        if !bound.contains(&local.0) {
            self.check_local_in_scope(local)?;
        }
        place.indices(&mut |i| self.check_scopes(Node::Expr(i), bound))
    }

    pub(super) fn check_place(&self, place: &StagedPlace) -> BuildResult<()> {
        if place.fn_id != self.fn_id {
            return Err(BuildError::ForeignLocal(place.root_name.clone()));
        }
        self.check_owner(place.index_owner, "<index>")?;
        let mut bound = HashSet::new();
        self.check_place_scopes(&place.place, &mut bound)
    }

    pub(super) fn alloc_local(&mut self, hint: &str, ty: Ty) -> BuildResult<(Local, String)> {
        let id = u32::try_from(self.locals.len())
            .map_err(|_| BuildError::CapacityOverflow("more than u32::MAX locals"))?;
        let base = sanitize_local_hint(hint);
        let name = if self.used_names.insert(base.clone()) {
            base
        } else {
            let sep = if base.ends_with('_') { "" } else { "_" };
            let k = self.suffixes.entry(base.clone()).or_default();
            loop {
                *k = k
                    .checked_add(1)
                    .ok_or(BuildError::CapacityOverflow("local name disambiguation"))?;
                let cand = format!("{base}{sep}{k}");
                if self.used_names.insert(cand.clone()) {
                    break cand;
                }
            }
        };
        let scope = self.enclosing.scope();
        self.locals.push(LocalDecl {
            name: name.clone(),
            ty,
        });
        self.local_scopes.push(scope);
        Ok((Local(id), name))
    }

    pub(super) fn alloc_label(&mut self, value_ty: Option<Ty>) -> BuildResult<Label> {
        let id = self.labels;
        self.labels = self
            .labels
            .checked_add(1)
            .ok_or(BuildError::CapacityOverflow("more than u32::MAX labels"))?;
        self.label_tys.push(value_ty);
        Ok(Label(id))
    }

    pub(super) fn const_val(&self, name: &str) -> BuildResult<StagedVal> {
        let Some(ty) = self.const_tys.get(name) else {
            return Err(BuildError::UnknownConst(name.into()));
        };
        Ok(StagedVal {
            expr: Expr {
                kind: ExprKind::Const(name.into()),
                ty: ty.clone(),
            },
            owner: ValOwner::for_mod(self.mod_id),
        })
    }

    pub(super) fn call(&self, func: &str, args: Vec<StagedArg>) -> BuildResult<StagedVal> {
        let sig = if func == self.name {
            FuncSig {
                params: self
                    .params
                    .iter()
                    .map(|p| (p.pass, self.locals[p.local.0 as usize].ty.clone()))
                    .collect(),
                ret: self.ret.clone(),
                sink: self.sink,
            }
        } else {
            self.func_sigs
                .get(func)
                .cloned()
                .ok_or_else(|| BuildError::UnknownFunc(func.into()))?
        };
        if sig.sink && !self.sink {
            return Err(BuildError::MissingSink {
                context: format!("call to `{func}`"),
            });
        }
        if args.len() != sig.params.len() {
            return Err(BuildError::ArityMismatch {
                context: format!("call to `{func}`"),
                expected: sig.params.len(),
                found: args.len(),
            });
        }
        let mut ir_args = Vec::with_capacity(args.len());
        for (idx, (arg, (pass, expected_ty))) in args.into_iter().zip(&sig.params).enumerate() {
            if arg.ty() != expected_ty {
                return Err(BuildError::TypeMismatch {
                    context: "call argument",
                    expected: format!("{expected_ty:?}"),
                    found: arg.ty().clone(),
                });
            }
            match (arg, *pass) {
                (StagedArg::Value(v), Pass::Value | Pass::Ref) => {
                    self.check_expr(&v.expr, v.owner)?;
                    ir_args.push(Arg::Value(v.expr));
                }
                (StagedArg::Place(p), Pass::RefMut) => {
                    self.check_place(&p)?;
                    if p.shared {
                        return Err(BuildError::WriteThroughSharedRef { local: p.root_name });
                    }
                    ir_args.push(Arg::Place(p.place));
                }
                (StagedArg::Place(p), Pass::Ref | Pass::Value) => {
                    self.check_place(&p)?;
                    ir_args.push(Arg::Place(p.place));
                }
                (StagedArg::Value(_), Pass::RefMut) => {
                    return Err(BuildError::InvalidPass {
                        func: func.into(),
                        param: idx,
                        detail: "cannot pass a value by &mut; pass a StagedArg::Place",
                    });
                }
            }
        }
        let passes: Vec<Pass> = sig.params.iter().map(|(p, _)| *p).collect();
        let mut fn_passes: HashMap<&str, Vec<Pass>> = self
            .func_sigs
            .iter()
            .map(|(k, v)| (k.as_str(), v.params.iter().map(|(p, _)| *p).collect()))
            .collect();
        fn_passes.insert(
            self.name.as_str(),
            self.params.iter().map(|p| p.pass).collect(),
        );
        if let Err((param, detail)) = crate::rust_emit::check_call_arg_borrows(
            &ir_args,
            &passes,
            &fn_passes,
            &self.ref_aliases,
        ) {
            return Err(BuildError::InvalidPass {
                func: func.into(),
                param,
                detail,
            });
        }
        Ok(StagedVal {
            expr: Expr {
                kind: ExprKind::Call {
                    func: func.into(),
                    args: ir_args,
                    sink: sig.sink,
                },
                ty: sig.ret,
            },
            owner: ValOwner::for_fn(self.fn_id),
        })
    }
}

/// Builder for one IR [`Func`]: declares parameters, then constructs statements in its body.
pub struct FnBuilder<'m> {
    state: FnState<'m>,
    stmts: Vec<Stmt>,
}

impl<'m> FnBuilder<'m> {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn new(
        budget: &'m mut NodeBudget,
        mod_id: u64,
        state_words: u64,
        name: String,
        ret: Ty,
        sink: bool,
        const_tys: &'m HashMap<String, Ty>,
        func_sigs: &'m HashMap<String, FuncSig>,
    ) -> BuildResult<Self> {
        let fn_id = alloc_fn_id()?;
        Ok(Self {
            state: FnState {
                budget,
                mod_id,
                state_words,
                fn_id,
                name,
                params: Vec::new(),
                sink,
                ret,
                locals: Vec::new(),
                local_scopes: Vec::new(),
                used_names: HashSet::new(),
                suffixes: HashMap::new(),
                enclosing: Enclosing::new(),
                labels: 0,
                label_tys: Vec::new(),
                body_started: false,
                ref_aliases: HashMap::new(),
                const_tys,
                func_sigs,
            },
            stmts: Vec::new(),
        })
    }

    /// Adds a parameter to the function. Must be called before [`Self::body`].
    pub fn param(&mut self, name: &str, ty: Ty, pass: Pass) -> BuildResult<StagedLocal> {
        if self.state.body_started {
            return Err(BuildError::SignatureMismatch {
                func: self.state.name.clone(),
                detail: "cannot add parameters after starting the function body".into(),
            });
        }
        let (local, actual_name) = self.state.alloc_local(name, ty.clone())?;
        self.state.params.push(Param { local, pass });
        Ok(StagedLocal {
            fn_id: self.state.fn_id,
            local,
            name: actual_name,
            ty,
            shared: pass == Pass::Ref,
        })
    }

    /// Adds a compile-time typed scalar parameter to the function. Must be called before
    /// [`Self::body`].
    pub fn param_typed<T: IrType>(&mut self, name: &str, pass: Pass) -> BuildResult<TypedLocal<T>> {
        if self.state.body_started {
            return Err(BuildError::SignatureMismatch {
                func: self.state.name.clone(),
                detail: "cannot add parameters after starting the function body".into(),
            });
        }
        let (local, actual_name) = self.state.alloc_local(name, T::ir_ty())?;
        self.state.params.push(Param { local, pass });
        Ok(TypedLocal {
            fn_id: self.state.fn_id,
            local,
            name: actual_name,
            shared: pass == Pass::Ref,
            _marker: PhantomData,
        })
    }

    /// Returns a [`BlockBuilder`] over the function's top-level body.
    pub fn body(&mut self) -> BlockBuilder<'_, 'm> {
        self.state.body_started = true;
        BlockBuilder {
            state: &mut self.state,
            stmts: &mut self.stmts,
        }
    }

    pub(super) fn finish(self) -> BuildResult<Func> {
        let body = Block { stmts: self.stmts };
        if !matches!(self.state.ret, Ty::Unit) && !block_diverges(&body) {
            return Err(BuildError::MissingReturn {
                func: self.state.name,
                ret: self.state.ret,
            });
        }
        Ok(Func {
            name: self.state.name,
            params: self.state.params,
            sink: self.state.sink,
            ret: self.state.ret,
            locals: self.state.locals,
            labels: self.state.labels,
            body,
        })
    }
}
