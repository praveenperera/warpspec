//! The bridge from the generator's Rust text to the IR
//!
//! The generator writes its model as Rust (gen/src/emit.rs). This module parses that text
//! with syn and lowers its device subset, every item outside the host-only `trace` and `live`
//! modules, to the IR, with the facts the host needs ([`Meta`]). An unsuffixed literal takes
//! the type its context gives it, found for untyped `let`s by a first inference pass over each
//! function, as Rust's inference would. Any construct outside the subset is an error, so a
//! model lowers faithfully or not at all

use std::cell::RefCell;
use std::collections::{BTreeMap, HashMap};

use syn::{
    BinOp as SynBin, Block as SynBlock, Expr as SynExpr, ExprBlock, ExprIf, ExprMatch, FnArg,
    GenericParam, Item, ItemConst, ItemFn, Lit, Pat, ReturnType, Stmt as SynStmt, Type,
    UnOp as SynUn,
};

use crate::gpu::Blocker;
use crate::ir::{
    ArenaFn, Arg, Arm, BinOp, Block, Const, ConstVal, Expr, ExprKind, Func, HostFn, Int, Intrinsic,
    Label, Live, Liveness, Local, LocalDecl, Meta, Module, Param, Pass, Place, PrunedTrace,
    SinkCall, Stmt, Table, Ty, UnOp, VisitOp,
};

mod arena;

type R<T> = Result<T, String>;

/// Lowers the generated model `src`, the generator's Rust output; a construct outside the
/// subset the IR holds is an [`Kind::UnsupportedConstruct`](crate::gpu::Kind) blocker naming it
pub fn lower(src: &str) -> Result<Module, Blocker> {
    lower_text(src, false).map_err(|why| Blocker::construct("GPU", why))
}

/// [`lower`], keeping the checks TLC makes on the states CONSTRAINT or ACTION_CONSTRAINT
/// prunes: each slot's `pruned_<k>`, the `Sink::pruned` calls that report its failures
/// ([`SinkCall::Pruned`]) and `INIT_PRUNED` ([`Meta::init_pruned`]), for a backend that runs
/// them ([`Meta::pruned_lowered`])
pub fn lower_checking_pruned(src: &str) -> Result<Module, Blocker> {
    lower_text(src, true).map_err(|why| Blocker::construct("GPU", why))
}

fn lower_text(src: &str, keep_pruned: bool) -> R<Module> {
    let mut file = syn::parse_file(src).map_err(|e| format!("parse the generated model: {e}"))?;
    let intern = arena::desugar(&mut file)?;
    let mut m = ModuleCx {
        keep_pruned,
        ..ModuleCx::default()
    };
    m.collect(&file)?;
    let mut funcs = Vec::new();
    for item in &file.items {
        if let Item::Fn(f) = item
            && let Some(sig) = m.fns.get(&ident_str(&f.sig.ident)).cloned()
        {
            funcs.push(FnCx::lower(&m, f, &sig)?);
        }
    }
    for name in ["successors", "invariants_hold", "fingerprint"] {
        if !m.fns.contains_key(name) {
            return Err(format!("the model has no {name}"));
        }
    }
    let mut consts = Vec::new();
    for item in &file.items {
        if let Item::Const(c) = item
            && let Some(k) = m.consts.get(&ident_str(&c.ident))
        {
            let ty = m.lower_ty(&k.ty)?;
            let value = m.const_val(&c.expr, &ty)?;
            consts.push(Const {
                name: ident_str(&c.ident),
                ty,
                value,
            });
        }
    }
    let u32_of = |name: &str| -> R<u32> {
        u32::try_from(m.int_const(name)?).map_err(|_| format!("{name} is not a u32"))
    };
    let meta = Meta {
        words: m.words,
        init: m.init.clone(),
        init_generated: u64::try_from(m.int_const("INIT_GENERATED")?)
            .map_err(|_| "INIT_GENERATED is not a u64")?,
        check_deadlock: m.int_const("CHECK_DEADLOCK")? != 0,
        invariant_names: m.invariant_names.clone(),
        inv_eval_error: u32_of("INV_EVAL_ERROR")?,
        inv_overflow: u32_of("INV_OVERFLOW")?,
        // under SYMMETRY the generator canonicalizes fingerprints with `canon`
        symmetry: file
            .items
            .iter()
            .any(|i| matches!(i, Item::Fn(f) if ident_str(&f.sig.ident) == "canon")),
        // a generator that predates VIEW support writes neither flag, and lowers no VIEW model
        view: m.consts.contains_key("VIEW") && m.int_const("VIEW")? != 0,
        view_init_error: m.consts.contains_key("INIT_ERROR") && m.int_const("INIT_ERROR")? != 0,
        // a generator that predates it writes none, and its models settle every failure
        inv_one_code: m.consts.contains_key("INV_ONE_CODE") && m.int_const("INV_ONE_CODE")? != 0,
        // written only for a model whose one word is its own key
        dense_key_bits: if m.consts.contains_key("DENSE_KEY_BITS") {
            u32_of("DENSE_KEY_BITS")?
        } else {
            0
        },
        pruned_checks: m.pruned_checks || funcs.iter().any(func_has_sink_pruned),
        pruned_lowered: keep_pruned,
        init_pruned: m.init_pruned.clone(),
        tlc_action_ids: m.tlc_action_ids.clone(),
        // the places of the pruned entries go with their codes, which a lowering that leaves
        // the checks out drops
        init_at: {
            let kept = m.init.len() / usize::try_from(m.words.max(1)).unwrap_or(1);
            let n = kept + m.init_pruned.len();
            if m.init_at.is_empty() {
                Vec::new()
            } else if m.init_at.len() < n {
                return Err(format!(
                    "INIT_AT has {} places for {n} entries",
                    m.init_at.len()
                ));
            } else {
                m.init_at[..n].to_vec()
            }
        },
        pruned_property: if keep_pruned && m.consts.contains_key("PRUNED_PROPERTY") {
            u32_of("PRUNED_PROPERTY")?
        } else {
            0
        },
        pruned_truncated: if keep_pruned && m.consts.contains_key("PRUNED_TRUNCATED") {
            u32_of("PRUNED_TRUNCATED")?
        } else {
            0
        },
        // the generator writes `rt_start` only in a model that calls the checker's runtime
        runtime: m.fns.contains_key("rt_start"),
        one_worker: m.consts.contains_key("RT_ONE_WORKER") && m.int_const("RT_ONE_WORKER")? != 0,
        prints: m.consts.contains_key("RT_PRINTS") && m.int_const("RT_PRINTS")? != 0,
        optimized: false,
        init_error: m.init_error.clone(),
        init_constraint_error: m.init_constraint_error.clone(),
    };
    // the atoms only the liveness pass reads: outside the subset, they are left out with the
    // reason, so the safety search still lowers
    let live = match m.live.take() {
        None => Liveness::Off,
        Some(Err(why)) => Liveness::Unsupported(why),
        Some(Ok(code)) => match code.lower(&mut m) {
            Ok(live) => Liveness::Lowered(live),
            Err(why) => Liveness::Unsupported(format!("live::{why}")),
        },
    };
    // the decoders only a trace ending in a pruned state runs: outside the subset, the trace
    // fails to print that state, and the search keeps its checks
    let pruned_trace = keep_pruned.then(|| {
        m.trace_items
            .take()
            .ok_or_else(|| "the model has no trace module".to_string())
            .and_then(|items| pruned_trace(&mut m, &items))
    });
    Ok(Module {
        consts,
        funcs,
        meta,
        live,
        pruned_trace,
        intern,
    })
}

/// The `trace` module's `pruned_var`, the universe decoders `u<n>` it calls and
/// `init_pruned_var`'s visitor calls
fn pruned_trace(m: &mut ModuleCx, items: &[Item]) -> R<PrunedTrace> {
    let fns: Vec<&ItemFn> = items
        .iter()
        .filter_map(|it| match it {
            Item::Fn(f) => Some(f),
            _ => None,
        })
        .collect();
    let decoder = |f: &ItemFn| {
        let n = ident_str(&f.sig.ident);
        n == "pruned_var"
            || n.strip_prefix('u')
                .is_some_and(|k| !k.is_empty() && k.bytes().all(|b| b.is_ascii_digit()))
    };
    m.in_trace = true;
    m.trace_fns.clear();
    let mut sigs = Vec::new();
    for f in fns.iter().filter(|f| decoder(f)) {
        let name = ident_str(&f.sig.ident);
        if m.fns.contains_key(&name) {
            m.trace_fns.clear();
            m.in_trace = false;
            return Err(format!("trace::{name} shares the name of a model function"));
        }
        let sig = match m.sig(f) {
            Ok(s) => s,
            Err(e) => {
                m.trace_fns.clear();
                m.in_trace = false;
                return Err(format!("trace::{e}"));
            }
        };
        sigs.push((*f, sig.clone()));
        m.trace_fns.insert(name, sig);
    }
    let mut funcs = Vec::new();
    let mut failed = None;
    for (f, sig) in &sigs {
        match FnCx::lower(m, f, sig) {
            Ok(func) => funcs.push(func),
            Err(e) => {
                failed = Some(format!("trace::{e}"));
                break;
            }
        }
    }
    m.trace_fns.clear();
    m.in_trace = false;
    if let Some(e) = failed {
        return Err(e);
    }
    if !funcs.iter().any(|f| f.name == "pruned_var") {
        return Err("the trace module has no pruned_var".into());
    }
    let init = match fns
        .iter()
        .find(|f| ident_str(&f.sig.ident) == "init_pruned_var")
    {
        Some(f) => init_pruned_ops(f)?,
        None => Vec::new(),
    };
    Ok(PrunedTrace {
        funcs,
        strings: m.strings.take(),
        init,
    })
}

/// Per `(j, i)`, the visitor calls that decode variable `i` of pruned initial state `j`
type InitOps = Vec<((usize, usize), Vec<VisitOp>)>;

/// `init_pruned_var`'s arms, `(j, i) => { v.int(3); .. }`, as the visitor calls each makes
fn init_pruned_ops(f: &ItemFn) -> R<InitOps> {
    let [SynStmt::Expr(SynExpr::Match(mt), _)] = f.block.stmts.as_slice() else {
        return Err("init_pruned_var is not one match".into());
    };
    let mut out = Vec::new();
    for arm in &mt.arms {
        if has_any_cfg(&arm.attrs) {
            return Err("conditional cfg attribute on match arm is unsupported".into());
        }
        let (j, i) = match &arm.pat {
            Pat::Wild(_) => continue,
            Pat::Tuple(t) if t.elems.len() == 2 => {
                let lit = |p: &Pat| match p {
                    Pat::Lit(syn::ExprLit {
                        lit: Lit::Int(n), ..
                    }) => n.base10_parse::<usize>().map_err(|e| e.to_string()),
                    _ => Err("an init_pruned_var arm that is not two indices".to_string()),
                };
                (lit(&t.elems[0])?, lit(&t.elems[1])?)
            }
            _ => return Err("an init_pruned_var arm that is not two indices".into()),
        };
        let mut ops = Vec::new();
        visit_ops(&arm.body, &mut ops)?;
        out.push(((j, i), ops));
    }
    Ok(out)
}

/// The constant visitor calls of `e`, a block of `v.<op>(literal)` calls
fn visit_ops(e: &SynExpr, ops: &mut Vec<VisitOp>) -> R<()> {
    match e {
        SynExpr::Block(b) => {
            for st in &b.block.stmts {
                match st {
                    SynStmt::Expr(x, _) => visit_ops(x, ops)?,
                    _ => return Err("an init_pruned_var statement that is no visitor call".into()),
                }
            }
            Ok(())
        }
        SynExpr::MethodCall(mc) => {
            let name = mc.method.to_string();
            let arg = mc.args.first();
            let str_arg = || match arg {
                Some(SynExpr::Lit(syn::ExprLit {
                    lit: Lit::Str(s), ..
                })) => Ok(s.value()),
                _ => Err(format!("v.{name} of no string literal")),
            };
            ops.push(match name.as_str() {
                "int" => VisitOp::Int(match arg {
                    Some(SynExpr::Lit(syn::ExprLit {
                        lit: Lit::Int(n), ..
                    })) => n.base10_parse::<i64>().map_err(|e| e.to_string())?,
                    Some(SynExpr::Unary(u)) if matches!(u.op, SynUn::Neg(_)) => match &*u.expr {
                        SynExpr::Lit(syn::ExprLit {
                            lit: Lit::Int(n), ..
                        }) => n
                            .base10_parse::<i128>()
                            .ok()
                            .and_then(|n| i64::try_from(-n).ok())
                            .ok_or("v.int of an integer past i64")?,
                        _ => return Err("v.int of no integer literal".into()),
                    },
                    _ => return Err("v.int of no integer literal".into()),
                }),
                "boolean" => VisitOp::Bool(match arg {
                    Some(SynExpr::Lit(syn::ExprLit {
                        lit: Lit::Bool(b), ..
                    })) => b.value,
                    _ => return Err("v.boolean of no bool literal".into()),
                }),
                "string" => VisitOp::String(str_arg()?),
                "model_value" => VisitOp::ModelValue(str_arg()?),
                "field" => VisitOp::Field(str_arg()?),
                "open" => VisitOp::Open(match arg {
                    Some(SynExpr::Path(p)) => kind_code(&p.path)?,
                    _ => return Err("v.open of no kind".into()),
                }),
                "close" => VisitOp::Close,
                _ => return Err(format!("unknown visitor call {name}")),
            });
            Ok(())
        }
        _ => Err(format!("an init_pruned_var arm holding {}", expr_kind(e))),
    }
}

/// `Kind::Set`, `Kind::Seq`, `Kind::Rec` or `Kind::Fun` as the visitor's kind code
fn kind_code(p: &syn::Path) -> R<u32> {
    let segs: Vec<String> = p.segments.iter().map(|s| ident_str(&s.ident)).collect();
    match segs
        .iter()
        .map(String::as_str)
        .collect::<Vec<_>>()
        .as_slice()
    {
        ["Kind", "Set"] => Ok(0),
        ["Kind", "Seq"] => Ok(1),
        ["Kind", "Rec"] => Ok(2),
        ["Kind", "Fun"] => Ok(3),
        _ => Err("an unknown value kind".into()),
    }
}

/// What the lowering takes from a model's `live` module before lowering its code
struct LiveCode {
    state_atoms: u64,
    step_atoms: u64,
    /// `state` and `step`, renamed `live_state` and `live_step`, with `out` given its length,
    /// `step_fault`, renamed `live_step_fault`, `init`, renamed `live_init` with `out` given its
    /// length, `atom_fault`, renamed `live_atom_fault`, and, under a VIEW, `tableau`, renamed
    /// `live_tableau` with `out` given its length, where the model has them
    fns: Vec<(ItemFn, Sig)>,
    tables: BTreeMap<String, Table>,
    /// All constant names declared inside `mod live` (blocks silent fallback to outer constants).
    local_consts: Vec<String>,
    /// All function names declared inside `mod live` (blocks silent fallback to outer functions
    /// such as top-level `fn tableau` when `live::tableau` is omitted).
    local_fns: Vec<String>,
}

impl LiveCode {
    fn install_live_consts(&self, m: &mut ModuleCx) {
        install_live_consts_map(m, self.state_atoms, self.step_atoms, &self.local_consts);
    }

    /// The `live` module's items: its atom functions, with their signatures, and its tables
    fn collect(m: &mut ModuleCx, items: &[&Item]) -> R<Self> {
        let consts: HashMap<String, &ItemConst> = items
            .iter()
            .filter_map(|it| match it {
                Item::Const(c) => Some((ident_str(&c.ident), c)),
                _ => None,
            })
            .collect();
        let local_consts: Vec<String> = consts.keys().cloned().collect();
        let local_fns: Vec<String> = items
            .iter()
            .filter_map(|it| match it {
                Item::Fn(f) => Some(ident_str(&f.sig.ident)),
                _ => None,
            })
            .collect();
        let get_item = |n: &str| {
            consts
                .get(n)
                .copied()
                .ok_or_else(|| format!("the live module has no {n}"))
        };
        let get = |n: &str| get_item(n).map(|c| &*c.expr);
        // Block silent fallback to outer constants for any local `const` declared in `mod live`
        // while evaluating `STATE_ATOMS` and `STEP_ATOMS`.
        m.in_live = true;
        m.live_consts.clear();
        for name in &local_consts {
            m.live_consts.insert(name.clone(), None);
        }
        let atoms_res = (|| -> R<(u64, u64)> {
            let check_atom_const = |n: &str| -> R<u64> {
                let item = get_item(n)?;
                if m.ty(&item.ty)? != T::Int(Int::U64) {
                    return Err(format!("{n} must have type usize or u64"));
                }
                u64::try_from(m.eval(&item.expr, &T::Int(Int::U64))?)
                    .map_err(|_| format!("{n} is negative"))
            };
            let sa = check_atom_const("STATE_ATOMS")?;
            let ea = check_atom_const("STEP_ATOMS")?;
            Ok((sa, ea))
        })();
        m.live_consts.clear();
        m.in_live = false;
        let (state_atoms, step_atoms) = atoms_res?;
        let mut tables = BTreeMap::new();
        for (key, n) in [
            ("atom_names", "ATOM_NAMES"),
            ("fair", "FAIR"),
            ("init", "INIT"),
            ("action", "ACTION"),
            ("checks", "CHECKS"),
            ("solutions", "SOLUTIONS"),
        ] {
            tables.insert(
                key.to_string(),
                table(get(n)?).map_err(|e| format!("{n}: {e}"))?,
            );
        }
        // the state atoms TLC's tableaux read, which only a VIEW's graph tests apart from the
        // rest; a model generated before it lacks them
        let view = m.consts.contains_key("VIEW") && m.int_const("VIEW")? != 0;
        if view && let Some(c) = consts.get("TABLEAU_ATOMS") {
            tables.insert(
                "tableau_atoms".to_string(),
                table(&c.expr).map_err(|e| format!("TABLEAU_ATOMS: {e}"))?,
            );
        }
        if let Some(c) = consts.get("SAFETY_SINKS") {
            tables.insert(
                "safety_sinks".to_string(),
                table(&c.expr).map_err(|e| format!("SAFETY_SINKS: {e}"))?,
            );
        }
        // Install `mod live` constants BEFORE parsing function signatures so helper parameter
        // and return types like `[u64; STATE_ATOMS]` resolve inside `mod live`'s own scope.
        m.in_live = true;
        install_live_consts_map(m, state_atoms, step_atoms, &local_consts);
        let res = Self::collect_fns(m, items, state_atoms, step_atoms, view, &tables);
        m.live_consts.clear();
        m.in_live = false;
        let fns = res?;
        Ok(Self {
            state_atoms,
            step_atoms,
            fns,
            tables,
            local_consts,
            local_fns,
        })
    }

    fn collect_fns(
        m: &ModuleCx,
        items: &[&Item],
        state_atoms: u64,
        step_atoms: u64,
        view: bool,
        tables: &BTreeMap<String, Table>,
    ) -> R<Vec<(ItemFn, Sig)>> {
        let mut fns = Vec::new();
        let words = |n: u64| n.div_ceil(64).max(1);
        for (name, words) in [("state", words(state_atoms)), ("step", words(step_atoms))] {
            let f = items
                .iter()
                .find_map(|it| match it {
                    Item::Fn(f) if ident_str(&f.sig.ident) == name => Some(f),
                    _ => None,
                })
                .ok_or_else(|| format!("the live module has no fn {name}"))?;
            let mut f = (*f).clone();
            f.sig.ident = syn::Ident::new(&format!("live_{name}"), f.sig.ident.span());
            // `out: &mut [u64]` or `&mut [u64; words]` (the last parameter) holds the atom bits
            let out =
                find_live_out_param(&mut f, m, words).map_err(|e| format!("live::{name}: {e}"))?;
            *out.ty = syn::parse_str::<Type>(&format!("&mut [u64; {words}]"))
                .map_err(|e| e.to_string())?;
            let sig = m.sig(&f)?;
            let ir_name = ident_str(&f.sig.ident);
            if m.fns.contains_key(&ir_name) {
                return Err(format!(
                    "live::{ir_name} collides with a top-level model function"
                ));
            }
            fns.push((f, sig));
        }
        // the [][A]_v conjuncts' checks told apart, which a model generated before it lacks
        if let Some(f) = items.iter().find_map(|it| match it {
            Item::Fn(f) if ident_str(&f.sig.ident) == "step_fault" => Some(f),
            _ => None,
        }) {
            let mut f = (*f).clone();
            f.sig.ident = syn::Ident::new("live_step_fault", f.sig.ident.span());
            if m.fns.contains_key("live_step_fault") {
                return Err(
                    "live::live_step_fault collides with a top-level model function".into(),
                );
            }
            let sig = m.sig(&f)?;
            fns.push((f, sig));
        }
        // the PROPERTIES' initial predicates alone, which the CPU's replay of Init after an
        // error in an initial state's tableau checks and a model generated before it lacks
        if let Some(f) = items.iter().find_map(|it| match it {
            Item::Fn(f) if ident_str(&f.sig.ident) == "init" => Some(f),
            _ => None,
        }) {
            let mut f = (*f).clone();
            f.sig.ident = syn::Ident::new("live_init", f.sig.ident.span());
            if m.fns.contains_key("live_init") {
                return Err("live::live_init collides with a top-level model function".into());
            }
            let out = find_live_out_param(&mut f, m, words(state_atoms))
                .map_err(|e| format!("live::init: {e}"))?;
            *out.ty = syn::parse_str::<Type>(&format!("&mut [u64; {}]", words(state_atoms)))
                .map_err(|e| e.to_string())?;
            let sig = m.sig(&f)?;
            fns.push((f, sig));
        }
        // the tableaux's atoms alone, which TLC tests on each successor under a VIEW
        if view
            && tables.contains_key("tableau_atoms")
            && let Some(f) = items.iter().find_map(|it| match it {
                Item::Fn(f) if ident_str(&f.sig.ident) == "tableau" => Some(f),
                _ => None,
            })
        {
            let mut f = (*f).clone();
            f.sig.ident = syn::Ident::new("live_tableau", f.sig.ident.span());
            if m.fns.contains_key("live_tableau") {
                return Err("live::live_tableau collides with a top-level model function".into());
            }
            let out = find_live_out_param(&mut f, m, words(state_atoms))
                .map_err(|e| format!("live::tableau: {e}"))?;
            *out.ty = syn::parse_str::<Type>(&format!("&mut [u64; {}]", words(state_atoms)))
                .map_err(|e| e.to_string())?;
            let sig = m.sig(&f)?;
            fns.push((f, sig));
        }
        // one atom's checks told apart, which a run reads once an atom raised an error and a
        // model generated before it lacks
        if let Some(f) = items.iter().find_map(|it| match it {
            Item::Fn(f) if ident_str(&f.sig.ident) == "atom_fault" => Some(f),
            _ => None,
        }) {
            let mut f = (*f).clone();
            f.sig.ident = syn::Ident::new("live_atom_fault", f.sig.ident.span());
            if m.fns.contains_key("live_atom_fault") {
                return Err(
                    "live::live_atom_fault collides with a top-level model function".into(),
                );
            }
            let sig = m.sig(&f)?;
            fns.push((f, sig));
        }
        // any additional helper functions defined inside `mod live` (e.g. from `LiveBuilder`)
        for it in items {
            let Item::Fn(f) = it else { continue };
            let name = ident_str(&f.sig.ident);
            if matches!(
                name.as_str(),
                "state" | "step" | "step_fault" | "init" | "tableau" | "atom_fault"
            ) {
                continue;
            }
            if matches!(
                name.as_str(),
                "live_state"
                    | "live_step"
                    | "live_init"
                    | "live_step_fault"
                    | "live_tableau"
                    | "live_atom_fault"
                    | "ON"
                    | "STATE_ATOMS"
                    | "STEP_ATOMS"
                    | "ATOM_NAMES"
                    | "FAIR"
                    | "INIT"
                    | "ACTION"
                    | "CHECKS"
                    | "SOLUTIONS"
                    | "TABLEAU_ATOMS"
                    | "SAFETY_SINKS"
            ) || crate::build::is_non_live_model_hook(&name)
            {
                return Err(format!("live::{name} uses a reserved liveness identifier"));
            }
            if m.fns.contains_key(&name)
                || fns
                    .iter()
                    .any(|(existing, _)| ident_str(&existing.sig.ident) == name)
            {
                return Err(format!("live::{name} collides with another function name"));
            }
            let sig = m.sig(f)?;
            fns.push(((*f).clone(), sig));
        }
        Ok(fns)
    }

    fn lower(&self, m: &mut ModuleCx) -> R<Live> {
        // Register `live` module-local function names and module-local constants while lowering
        // liveness bodies so unqualified references resolve to `live`'s own items while `super::`
        // resolves to top-level model items.
        m.in_live = true;
        m.live_fns.clear();
        for name in &self.local_fns {
            m.live_fns.insert(name.clone(), None);
        }
        self.install_live_consts(m);
        for (f, sig) in &self.fns {
            let ir_name = ident_str(&f.sig.ident);
            let local_name = match ir_name.as_str() {
                "live_state" => "state",
                "live_step" => "step",
                "live_init" => "init",
                "live_step_fault" => "step_fault",
                "live_atom_fault" => "atom_fault",
                "live_tableau" => "tableau",
                other => other,
            }
            .to_string();
            if matches!(
                m.live_fns
                    .insert(local_name.clone(), Some((ir_name, sig.clone()))),
                Some(Some(_))
            ) {
                m.live_fns.clear();
                m.live_consts.clear();
                m.in_live = false;
                return Err(format!(
                    "live::{local_name} collides with another live function"
                ));
            }
        }
        let funcs = self
            .fns
            .iter()
            .map(|(f, sig)| FnCx::lower(m, f, sig))
            .collect::<R<_>>();
        m.live_fns.clear();
        m.live_consts.clear();
        m.in_live = false;
        Ok(Live {
            state_atoms: self.state_atoms,
            step_atoms: self.step_atoms,
            funcs: funcs?,
            tables: self.tables.clone(),
        })
    }
}

fn install_live_consts_map(
    m: &mut ModuleCx,
    state_atoms: u64,
    step_atoms: u64,
    local_consts: &[String],
) {
    m.live_consts.clear();
    // Every `const` declared inside `mod live` blocks fallback to outer items of the same name.
    // Do NOT unconditionally insert optional names like `TABLEAU_ATOMS` when absent from `mod live`.
    for name in local_consts {
        m.live_consts.insert(name.clone(), None);
    }
    m.live_consts.insert(
        "ON".to_string(),
        Some((
            Expr {
                kind: ExprKind::Bool(true),
                ty: Ty::Bool,
            },
            T::Bool,
        )),
    );
    m.live_consts.insert(
        "STATE_ATOMS".to_string(),
        Some((
            Expr {
                kind: ExprKind::Int(i128::from(state_atoms)),
                ty: Ty::Int(Int::U64),
            },
            T::Int(Int::U64),
        )),
    );
    m.live_consts.insert(
        "STEP_ATOMS".to_string(),
        Some((
            Expr {
                kind: ExprKind::Int(i128::from(step_atoms)),
                ty: Ty::Int(Int::U64),
            },
            T::Int(Int::U64),
        )),
    );
}

/// A constant table of the `live` module
fn table(e: &SynExpr) -> R<Table> {
    if has_any_cfg(expr_attrs(e)) {
        return Err("conditional cfg attribute in liveness table is unsupported".into());
    }
    let list = |es: &mut dyn Iterator<Item = &SynExpr>| es.map(table).collect::<R<_>>();
    Ok(match e {
        SynExpr::Reference(r) => table(&r.expr)?,
        SynExpr::Paren(p) => table(&p.expr)?,
        SynExpr::Group(g) => table(&g.expr)?,
        SynExpr::Array(a) => Table::List(list(&mut a.elems.iter())?),
        SynExpr::Tuple(t) => Table::List(list(&mut t.elems.iter())?),
        SynExpr::Lit(l) => match &l.lit {
            Lit::Str(s) => Table::Str(s.value()),
            Lit::Bool(b) => Table::Bool(b.value),
            Lit::Int(i) => Table::Int(i.base10_parse::<u64>().map_err(|e| e.to_string())?),
            _ => return Err("unsupported literal".into()),
        },
        _ => return Err(format!("unsupported table entry {}", expr_kind(e))),
    })
}

/// A type during lowering: the IR's types plus the forms only inference and the signatures
/// need
#[derive(Clone, Debug, PartialEq)]
enum T {
    Bool,
    Int(Int),
    Array(Box<T>, u64),
    Tuple(Vec<T>),
    Unit,
    /// A reference, mutable or not
    Ref(Box<T>, bool),
    /// The generic `S: Sink` parameter of `successors`
    Sink,
    /// The empty `Params` struct, whose parameters and arguments are dropped
    Params,
    /// An unsuffixed integer literal, typed by its context
    Lit,
    /// The integer type of an untyped `let`, found by the inference pass
    Var(usize),
}

impl T {
    fn deref(&self) -> &T {
        match self {
            T::Ref(t, _) => t.deref(),
            t => t,
        }
    }

    fn int(&self) -> Option<Int> {
        match self.deref() {
            T::Int(i) => Some(*i),
            _ => None,
        }
    }
}

/// The integer type an untyped literal or `let` has when nothing pins it, as in Rust
const DEFAULT_INT: Int = Int::I32;

/// A program-scope constant
#[derive(Clone, Debug)]
struct ConstCx {
    ty: T,
    /// Its value, for integers and bools
    value: Option<i128>,
}

/// How one Rust parameter is lowered
#[derive(Clone, Debug, PartialEq)]
enum ParamKind {
    Kept(T),
    /// `p: &Params`, dropped
    Params,
    /// `sink: &mut S`, the function's sink
    Sink,
}

/// A function's signature
#[derive(Clone, Debug)]
struct Sig {
    params: Vec<ParamKind>,
    ret: T,
}

impl Sig {
    fn sink(&self) -> bool {
        self.params.contains(&ParamKind::Sink)
    }
}

/// Items the device code doesn't use, or that every backend's kernels provide themselves
const SKIP_FNS: &[&str] = &["load", "store", "successors_inline", "slot_of"];

/// Whether an item belongs to the checks TLC makes on the states and steps CONSTRAINT or
/// ACTION_CONSTRAINT prunes. The lowered kernels do not make them, as the default CUDA build
/// does not (`warpspec_gpu_pruned_checks`), so they are dropped with each
/// `if S::PRUNED && ..` that calls them, and `Meta::pruned_checks` records that the model had
/// them, for `lower_model` to refuse it
fn pruned_check(name: &str) -> bool {
    matches!(
        name,
        "pruned" | "INIT_PRUNED" | "PRUNED_PROPERTY" | "PRUNED_TRUNCATED" | "HAS_PRUNED_CHECKS"
    ) || pruned_slot(name)
}

/// Whether `name` is a slot's `pruned_<k>`, which the generator writes only for a slot whose
/// pruned successors have checks to make
fn pruned_slot(name: &str) -> bool {
    name.strip_prefix("pruned_")
        .is_some_and(|k| !k.is_empty() && k.bytes().all(|b| b.is_ascii_digit()))
}

/// Whether `cond` is `S::PRUNED && ..`, which holds only for a sink that asks for the checks
/// on pruned successors, which the lowered kernels never do
fn asks_pruned(cond: &SynExpr) -> bool {
    match cond {
        SynExpr::Binary(b) if matches!(b.op, SynBin::And(_)) => asks_pruned(&b.left),
        SynExpr::Path(p) => {
            let segs: Vec<String> = p
                .path
                .segments
                .iter()
                .map(|s| ident_str(&s.ident))
                .collect();
            segs == ["S", "PRUNED"]
        }
        _ => false,
    }
}

#[derive(Default)]
struct ModuleCx {
    words: u64,
    /// Whether the model checks pruned states
    pruned_checks: bool,
    /// Whether the lowering keeps those checks rather than leaving them out
    keep_pruned: bool,
    /// `INIT_PRUNED`'s codes, when the lowering keeps the checks
    init_pruned: Vec<u32>,
    /// `INIT_AT`: the places in Init's order of `INIT`'s states, then of `INIT_PRUNED`'s
    init_at: Vec<u32>,
    tlc_action_ids: Vec<u32>,
    /// The `trace` module's items, when the lowering keeps the checks
    trace_items: Option<Vec<Item>>,
    /// Set while the trace module's decoders lower: their visitor `v` is dropped like
    /// `Params`, and its calls become the `Visit*` host calls
    in_trace: bool,
    /// The strings the decoders' visitor calls name, by index
    strings: RefCell<Vec<String>>,
    consts: HashMap<String, ConstCx>,
    fns: HashMap<String, Sig>,
    /// While lowering `mod live`, shadows every `fn` declared inside `mod live` (`Some` for
    /// lowered functions, `None` for unlowered ones such as `tableau` when `VIEW` is off) so
    /// unqualified calls never silently fall back to top-level functions.
    live_fns: HashMap<String, Option<(String, Sig)>>,
    /// While lowering `mod trace`, maps trace-local decoder names (`pruned_var`, `u0`, ...) to
    /// their signatures without polluting top-level `fns` (so `super::` resolves strictly to
    /// top-level model functions).
    trace_fns: HashMap<String, Sig>,
    /// While lowering `mod live`, shadows every `const` declared inside `mod live`
    /// (`ON`, `STATE_ATOMS`, `STEP_ATOMS` as `Some`, tables and unsupported local consts as `None`)
    /// so unqualified references never silently resolve to outer constants.
    live_consts: HashMap<String, Option<(Expr, T)>>,
    init: Vec<u64>,
    invariant_names: Vec<String>,
    /// `INIT_EVAL_ERROR`, which a model from an older generator leaves out
    init_error: String,
    /// `INIT_CONSTRAINT_ERROR`, which a model from an older generator leaves out
    init_constraint_error: String,
    /// The `live` module when the PROPERTIES need the liveness pass, or why it is outside the
    /// subset
    live: Option<R<LiveCode>>,
    /// Whether we are currently resolving items inside `mod live` (only there does `super::`
    /// refer to the enclosing model file's top-level items).
    in_live: bool,
}

/// The arena operation a path `gm::name` names, or why it names none
fn arena_fn(p: &syn::Path) -> Option<R<ArenaFn>> {
    let segs: Vec<String> = p.segments.iter().map(|s| ident_str(&s.ident)).collect();
    match segs.as_slice() {
        [m, n] if m == "gm" => {
            Some(ArenaFn::from_name(n).ok_or_else(|| format!("unsupported arena call gm::{n}")))
        }
        _ => None,
    }
}

/// The lowering type of an IR type the arena's signatures name
fn t_of(t: &Ty) -> T {
    match t {
        Ty::Bool => T::Bool,
        Ty::Int(i) => T::Int(*i),
        Ty::Tuple(ts) => T::Tuple(ts.iter().map(t_of).collect()),
        Ty::Unit => T::Unit,
        Ty::Array(t, n) => T::Array(Box::new(t_of(t)), *n),
    }
}

/// Whether an item is compiled for the host only: `#[cfg(not(target_arch = "nvptx64"))]`
/// marks the trace and liveness modules, and the device code has no other cfg
/// The runtime function a path `rt::name` names
fn host_fn(p: &syn::Path) -> Option<HostFn> {
    let segs: Vec<String> = p.segments.iter().map(|s| ident_str(&s.ident)).collect();
    match segs.as_slice() {
        [m, n] if m == "rt" => HostFn::from_name(n),
        _ => None,
    }
}

/// Finds and validates the output-buffer parameter of a `mod live` hook (`state`, `step`,
/// `init`, `tableau`): the final parameter must be `&mut [u64]` or `&mut [u64; words]`.
/// Never rewrites an earlier parameter or an array of a different length.
fn find_live_out_param<'a>(f: &'a mut ItemFn, m: &ModuleCx, words: u64) -> R<&'a mut syn::PatType> {
    let Some(FnArg::Typed(pt)) = f.sig.inputs.last_mut() else {
        return Err("has no out parameter".into());
    };
    let Type::Reference(r) = &*pt.ty else {
        return Err("out parameter must be &mut [u64] or &mut [u64; words]".into());
    };
    if r.mutability.is_none() {
        return Err("out parameter must be &mut [u64] or &mut [u64; words]".into());
    }
    let is_u64 = |t: &Type| {
        matches!(
            t,
            Type::Path(p) if p.path.get_ident().is_some_and(|id| ident_str(id) == "u64")
        )
    };
    match &*r.elem {
        Type::Slice(sl) if is_u64(&sl.elem) => Ok(pt),
        Type::Array(arr) if is_u64(&arr.elem) => {
            let n = u64::try_from(m.eval(&arr.len, &T::Int(Int::U64))?)
                .map_err(|_| "out parameter array length out of range")?;
            if n != words {
                return Err(format!(
                    "out parameter has length {n}, expected {words} words"
                ));
            }
            Ok(pt)
        }
        _ => Err("out parameter must be &mut [u64] or &mut [u64; words]".into()),
    }
}

/// Normalizes a Rust identifier by stripping any `r#` raw-identifier prefix, matching Rust's own
/// name resolution where `r#foo` and `foo` denote the same identifier.
fn ident_str(id: &syn::Ident) -> String {
    let s = id.to_string();
    s.strip_prefix("r#").unwrap_or(&s).to_string()
}

/// Returns the attributes attached directly to a `syn::Expr`.
fn expr_attrs(e: &SynExpr) -> &[syn::Attribute] {
    match e {
        SynExpr::Array(x) => &x.attrs,
        SynExpr::Assign(x) => &x.attrs,
        SynExpr::Async(x) => &x.attrs,
        SynExpr::Await(x) => &x.attrs,
        SynExpr::Binary(x) => &x.attrs,
        SynExpr::Block(x) => &x.attrs,
        SynExpr::Break(x) => &x.attrs,
        SynExpr::Call(x) => &x.attrs,
        SynExpr::Cast(x) => &x.attrs,
        SynExpr::Closure(x) => &x.attrs,
        SynExpr::Const(x) => &x.attrs,
        SynExpr::Continue(x) => &x.attrs,
        SynExpr::Field(x) => &x.attrs,
        SynExpr::ForLoop(x) => &x.attrs,
        SynExpr::Group(x) => &x.attrs,
        SynExpr::If(x) => &x.attrs,
        SynExpr::Index(x) => &x.attrs,
        SynExpr::Infer(x) => &x.attrs,
        SynExpr::Let(x) => &x.attrs,
        SynExpr::Lit(x) => &x.attrs,
        SynExpr::Loop(x) => &x.attrs,
        SynExpr::Macro(x) => &x.attrs,
        SynExpr::Match(x) => &x.attrs,
        SynExpr::MethodCall(x) => &x.attrs,
        SynExpr::Paren(x) => &x.attrs,
        SynExpr::Path(x) => &x.attrs,
        SynExpr::Range(x) => &x.attrs,
        SynExpr::RawAddr(x) => &x.attrs,
        SynExpr::Reference(x) => &x.attrs,
        SynExpr::Repeat(x) => &x.attrs,
        SynExpr::Return(x) => &x.attrs,
        SynExpr::Struct(x) => &x.attrs,
        SynExpr::Try(x) => &x.attrs,
        SynExpr::TryBlock(x) => &x.attrs,
        SynExpr::Tuple(x) => &x.attrs,
        SynExpr::Unary(x) => &x.attrs,
        SynExpr::Unsafe(x) => &x.attrs,
        SynExpr::While(x) => &x.attrs,
        SynExpr::Yield(x) => &x.attrs,
        _ => &[],
    }
}

/// Whether `u` is `use super::*;` (the only import allowed inside `mod live`).
fn is_use_super_glob(u: &syn::ItemUse) -> bool {
    matches!(
        &u.tree,
        syn::UseTree::Path(p) if ident_str(&p.ident) == "super" && matches!(&*p.tree, syn::UseTree::Glob(_))
    )
}

/// Returns the normalized final path segment name of an attribute path (e.g. `#[r#cfg(...)]`,
/// `#[core::cfg(...)]`, `#[cfg_attr(...)]`).
fn attr_name(attr: &syn::Attribute) -> Option<String> {
    attr.path().segments.last().map(|s| ident_str(&s.ident))
}

/// Whether `attrs` contains any conditional compilation attribute (`#[cfg(...)]`,
/// `#[r#cfg(...)]`, `#[core::cfg(...)]`, `#[cfg_attr(...)]`, etc.).
fn has_any_cfg(attrs: &[syn::Attribute]) -> bool {
    attrs
        .iter()
        .any(|a| matches!(attr_name(a).as_deref(), Some("cfg" | "cfg_attr")))
}

/// Whether `attr` is the exact host-only `#[cfg(not(target_arch = "nvptx64"))]`.
fn is_not_nvptx64_cfg(attr: &syn::Attribute) -> bool {
    let syn::Meta::List(list) = &attr.meta else {
        return false;
    };
    if list
        .path
        .get_ident()
        .is_none_or(|id| ident_str(id) != "cfg")
    {
        return false;
    }
    let Ok(inner) = list.parse_args::<syn::MetaList>() else {
        return false;
    };
    if inner
        .path
        .get_ident()
        .is_none_or(|id| ident_str(id) != "not")
    {
        return false;
    }
    let Ok(nv) = inner.parse_args::<syn::MetaNameValue>() else {
        return false;
    };
    nv.path
        .get_ident()
        .is_some_and(|id| ident_str(id) == "target_arch")
        && matches!(
            &nv.value,
            SynExpr::Lit(syn::ExprLit {
                lit: Lit::Str(s),
                ..
            }) if s.value() == "nvptx64"
        )
}

/// Whether `attrs` on `mod live` contains only unconditionally-active attributes or the standard
/// host-only `#[cfg(not(target_arch = "nvptx64"))]`.
fn allowed_live_mod_attrs(attrs: &[syn::Attribute]) -> bool {
    attrs.iter().all(|a| match attr_name(a).as_deref() {
        Some("cfg_attr") => false,
        Some("cfg") => is_not_nvptx64_cfg(a),
        _ => true,
    })
}

/// Whether `attr` is a `#[cfg_attr(<cond>, <hint>, ...)]` where every conditionally-applied
/// attribute is a pure optimization/lint hint (`inline`, `cold`, `allow`) rather than another
/// `cfg` or item-removing attribute.
fn is_inline_only_cfg_attr(attr: &syn::Attribute) -> bool {
    let syn::Meta::List(list) = &attr.meta else {
        return false;
    };
    let Ok(items) = list.parse_args_with(
        syn::punctuated::Punctuated::<syn::Meta, syn::Token![,]>::parse_terminated,
    ) else {
        return false;
    };
    items.len() >= 2
        && items.iter().skip(1).all(|m| {
            let name = m.path().segments.last().map(|s| ident_str(&s.ident));
            matches!(name.as_deref(), Some("inline" | "cold" | "allow"))
        })
}

fn host_only(attrs: &[syn::Attribute]) -> bool {
    attrs
        .iter()
        .any(|a| matches!(attr_name(a).as_deref(), Some("cfg")))
}

/// Checks whether a `use` tree binds any primitive integer type name (e.g. `i32`, `u64`,
/// including `use aliases::i32::{self};` or a top-level glob `use aliases::*;`).
fn use_tree_shadows_int(tree: &syn::UseTree, parent: Option<&str>) -> Option<String> {
    match tree {
        syn::UseTree::Path(p) => {
            let seg = ident_str(&p.ident);
            use_tree_shadows_int(&p.tree, Some(&seg))
        }
        syn::UseTree::Name(n) => {
            let s = ident_str(&n.ident);
            let bound = if s == "self" {
                parent.unwrap_or("")
            } else {
                s.as_str()
            };
            Int::from_rust(bound).map(|_| bound.to_string())
        }
        syn::UseTree::Rename(r) => {
            let s = ident_str(&r.rename);
            Int::from_rust(&s).map(|_| s)
        }
        syn::UseTree::Group(g) => g.items.iter().find_map(|t| use_tree_shadows_int(t, parent)),
        syn::UseTree::Glob(_) => Some("*".to_string()),
    }
}

/// Checks whether a top-level item shadows a Rust primitive integer type name (`i32`, `u64`, ...),
/// which would alter resolution of associated constants like `i32::MIN`.
fn item_shadows_int(item: &Item) -> Option<String> {
    let check = |id: &syn::Ident| {
        let s = ident_str(id);
        Int::from_rust(&s).map(|_| s)
    };
    match item {
        Item::Mod(m) => check(&m.ident),
        Item::Struct(s) => check(&s.ident),
        Item::Enum(e) => check(&e.ident),
        Item::Union(u) => check(&u.ident),
        Item::Type(t) => check(&t.ident),
        Item::Trait(t) => check(&t.ident),
        Item::TraitAlias(ta) => check(&ta.ident),
        Item::ExternCrate(ec) => ec
            .rename
            .as_ref()
            .map(|(_, id)| check(id))
            .unwrap_or_else(|| check(&ec.ident)),
        Item::Const(c) => check(&c.ident),
        Item::Static(s) => check(&s.ident),
        Item::Use(u) => use_tree_shadows_int(&u.tree, None),
        Item::Macro(_) => Some("<macro>".to_string()),
        _ => None,
    }
}

fn ident_of(p: &syn::Path) -> Option<String> {
    p.get_ident().map(ident_str)
}

/// An integer literal's value: a u128 above i128::MAX as its two's-complement twin
fn lit_value(li: &syn::LitInt) -> R<i128> {
    li.base10_parse::<i128>()
        .or_else(|_| li.base10_parse::<u128>().map(|v| v as i128))
        .map_err(|e| e.to_string())
}

impl ModuleCx {
    fn int_const(&self, name: &str) -> R<i128> {
        self.consts
            .get(name)
            .and_then(|c| c.value)
            .ok_or_else(|| format!("the model has no constant {name}"))
    }

    /// The type a Rust type names
    fn ty(&self, t: &Type) -> R<T> {
        Ok(match t {
            Type::Path(p) => {
                let name = ident_of(&p.path)
                    .ok_or_else(|| format!("unsupported type path {}", quote_ty(t)))?;
                match name.as_str() {
                    "bool" => T::Bool,
                    "State" => T::Array(Box::new(T::Int(Int::U64)), self.words),
                    "Params" => T::Params,
                    "S" => T::Sink,
                    n => T::Int(Int::from_rust(n).ok_or_else(|| format!("unsupported type {n}"))?),
                }
            }
            Type::Array(a) => {
                let n = self.eval(&a.len, &T::Int(Int::U64))?;
                T::Array(
                    Box::new(self.ty(&a.elem)?),
                    u64::try_from(n).map_err(|_| "negative array length")?,
                )
            }
            Type::Tuple(tt) if tt.elems.is_empty() => T::Unit,
            Type::Tuple(tt) => T::Tuple(tt.elems.iter().map(|e| self.ty(e)).collect::<R<_>>()?),
            Type::Reference(r) => T::Ref(Box::new(self.ty(&r.elem)?), r.mutability.is_some()),
            Type::Paren(p) => self.ty(&p.elem)?,
            other => return Err(format!("unsupported type {}", quote_ty(other))),
        })
    }

    /// The IR type of a value of type `t`
    fn lower_ty(&self, t: &T) -> R<Ty> {
        Ok(match t {
            T::Bool => Ty::Bool,
            T::Int(i) => Ty::Int(*i),
            T::Array(e, n) => Ty::Array(Box::new(self.lower_ty(e)?), *n),
            T::Tuple(ts) => Ty::Tuple(ts.iter().map(|t| self.lower_ty(t)).collect::<R<_>>()?),
            T::Unit => Ty::Unit,
            T::Ref(t, _) => self.lower_ty(t)?,
            T::Lit | T::Var(_) => Ty::Int(DEFAULT_INT),
            other => return Err(format!("no value type for {other:?}")),
        })
    }

    /// The value of the constant expression `e` of type `t`, a bool or an integer type, in
    /// two's complement wrapped to `t`, so unsigned division and shifts and a bool's `!` keep
    /// their Rust meaning
    fn eval(&self, e: &SynExpr, t: &T) -> R<i128> {
        if has_any_cfg(expr_attrs(e)) {
            return Err("conditional cfg attribute in constant expression is unsupported".into());
        }
        let int = match t {
            T::Bool => None,
            T::Int(i) => Some(*i),
            _ => return Err(format!("a constant of type {t:?}")),
        };
        let v = match e {
            SynExpr::Lit(l) => match &l.lit {
                Lit::Int(i) => lit_value(i)?,
                Lit::Bool(b) => i128::from(b.value),
                _ => return Err("non-integer literal in a constant".into()),
            },
            SynExpr::Paren(p) => self.eval(&p.expr, t)?,
            SynExpr::Group(g) => self.eval(&g.expr, t)?,
            SynExpr::Unary(u) => match (u.op, int) {
                (SynUn::Neg(_), Some(_)) => self.eval(&u.expr, t)?.wrapping_neg(),
                (SynUn::Not(_), Some(_)) => !self.eval(&u.expr, t)?,
                (SynUn::Not(_), None) => i128::from(self.eval(&u.expr, t)? == 0),
                _ => return Err("unsupported unary operator in a constant".into()),
            },
            SynExpr::Cast(c) => {
                let to = self.ty(&c.ty)?;
                // a lone literal takes the cast's type, and any other operand with no type
                // of its own is an i32, as Rust infers them: `3000000000 as u64` is
                // 3000000000, `(1 << 8) as u8` is 0
                let from = if is_lone_lit(&c.expr) {
                    to.clone()
                } else {
                    self.const_ty(&c.expr).unwrap_or(T::Int(Int::I32))
                };
                let v = self.eval(&c.expr, &from)?;
                match (to, int) {
                    (T::Int(i), Some(_)) => i.wrap(v),
                    _ => return Err("unsupported cast in a constant".into()),
                }
            }
            SynExpr::Path(p) => {
                let segs: Vec<String> = p
                    .path
                    .segments
                    .iter()
                    .map(|s| ident_str(&s.ident))
                    .collect();
                match segs.as_slice() {
                    [n] => {
                        if let Some(live_c) = self.live_consts.get(n.as_str()) {
                            match live_c {
                                Some((
                                    Expr {
                                        kind: ExprKind::Bool(b),
                                        ..
                                    },
                                    _,
                                )) => i128::from(*b),
                                Some((
                                    Expr {
                                        kind: ExprKind::Int(v),
                                        ..
                                    },
                                    _,
                                )) => *v,
                                _ => {
                                    return Err(format!(
                                        "live::{n} is a liveness table, not a scalar constant"
                                    ));
                                }
                            }
                        } else {
                            self.consts
                                .get(n)
                                .and_then(|c| c.value)
                                .ok_or_else(|| format!("unknown constant {n}"))?
                        }
                    }
                    [s, n] if s == "super" && (self.in_live || self.in_trace) => self
                        .consts
                        .get(n)
                        .and_then(|c| c.value)
                        .ok_or_else(|| format!("unknown constant super::{n}"))?,
                    [t, which] => {
                        let i = Int::from_rust(t)
                            .ok_or_else(|| format!("unknown path {t}::{which}"))?;
                        match which.as_str() {
                            // u128::MAX is all ones, -1 as its i128 twin
                            "MAX" => i.max().unwrap_or(-1),
                            "MIN" => i.min(),
                            _ => return Err(format!("unknown path {t}::{which}")),
                        }
                    }
                    _ => return Err("unsupported path in a constant".into()),
                }
            }
            SynExpr::Binary(b) => {
                let l = self.eval(&b.left, t)?;
                let shift = matches!(b.op, SynBin::Shl(_) | SynBin::Shr(_));
                let r = if shift {
                    let by = self.const_ty(&b.right).unwrap_or(T::Int(Int::I32));
                    self.eval(&b.right, &by)?
                } else {
                    self.eval(&b.right, t)?
                };
                let Some(i) = int else {
                    return Ok(match b.op {
                        SynBin::BitAnd(_) | SynBin::And(_) => l & r,
                        SynBin::BitOr(_) | SynBin::Or(_) => l | r,
                        SynBin::BitXor(_) => l ^ r,
                        _ => return Err("unsupported bool operator in a constant".into()),
                    });
                };
                // an unsigned value is its own bits, u128's above i128::MAX included
                let (lu, ru) = (l as u128, r as u128);
                let bits = i128::from(i.bits());
                match b.op {
                    SynBin::Add(_) => l.wrapping_add(r),
                    SynBin::Sub(_) => l.wrapping_sub(r),
                    SynBin::Mul(_) => l.wrapping_mul(r),
                    SynBin::Div(_) if r != 0 && i.signed() => l.wrapping_div(r),
                    SynBin::Rem(_) if r != 0 && i.signed() => l.wrapping_rem(r),
                    SynBin::Div(_) if r != 0 => (lu / ru) as i128,
                    SynBin::Rem(_) if r != 0 => (lu % ru) as i128,
                    SynBin::Shl(_) if (0..bits).contains(&r) => l.wrapping_shl(r as u32),
                    SynBin::Shr(_) if (0..bits).contains(&r) && i.signed() => l >> r,
                    SynBin::Shr(_) if (0..bits).contains(&r) => (lu >> r) as i128,
                    SynBin::BitAnd(_) => l & r,
                    SynBin::BitOr(_) => l | r,
                    SynBin::BitXor(_) => l ^ r,
                    _ => return Err("unsupported operator in a constant".into()),
                }
            }
            _ => return Err("unsupported constant expression".into()),
        };
        Ok(match int {
            Some(i) => i.wrap(v),
            None if v == 0 || v == 1 => v,
            None => return Err("a bool constant that is not 0 or 1".into()),
        })
    }

    /// The type a constant expression has on its own, from a suffix, a cast or a typed
    /// constant; `None` for an untyped literal, whose type the context gives
    fn const_ty(&self, e: &SynExpr) -> Option<T> {
        match e {
            SynExpr::Lit(l) => match &l.lit {
                Lit::Int(i) => Int::from_rust(i.suffix()).map(T::Int),
                Lit::Bool(_) => Some(T::Bool),
                _ => None,
            },
            SynExpr::Paren(p) => self.const_ty(&p.expr),
            SynExpr::Group(g) => self.const_ty(&g.expr),
            SynExpr::Unary(u) => self.const_ty(&u.expr),
            SynExpr::Cast(c) => self.ty(&c.ty).ok(),
            SynExpr::Path(p) => {
                let segs: Vec<String> = p
                    .path
                    .segments
                    .iter()
                    .map(|s| ident_str(&s.ident))
                    .collect();
                match segs.as_slice() {
                    [n] => {
                        if let Some(live_c) = self.live_consts.get(n.as_str()) {
                            live_c.as_ref().map(|(_, t)| t.clone())
                        } else {
                            self.consts.get(n).map(|c| c.ty.clone())
                        }
                    }
                    [s, n] if s == "super" && (self.in_live || self.in_trace) => {
                        self.consts.get(n).map(|c| c.ty.clone())
                    }
                    [t, _] => Int::from_rust(t).map(T::Int),
                    _ => None,
                }
            }
            SynExpr::Binary(b) if matches!(b.op, SynBin::Shl(_) | SynBin::Shr(_)) => {
                self.const_ty(&b.left)
            }
            SynExpr::Binary(b) => self.const_ty(&b.left).or_else(|| self.const_ty(&b.right)),
            _ => None,
        }
    }

    /// Reads the constants, signatures and metadata before any code is lowered
    fn collect(&mut self, file: &syn::File) -> R<()> {
        let mut seen_live_mod = false;
        let mut live_items = None;
        let mut init_pruned = None;
        for item in &file.items {
            if let Some(prim) = item_shadows_int(item) {
                return Err(format!(
                    "shadowing primitive integer type `{prim}` is unsupported"
                ));
            }
            if let Item::Const(c) = item
                && has_any_cfg(&c.attrs)
            {
                return Err("conditional cfg attribute on constant is unsupported".into());
            }
            if let Item::Fn(f) = item
                && f.attrs.iter().any(|a| {
                    matches!(attr_name(a).as_deref(), Some("cfg_attr"))
                        && !is_inline_only_cfg_attr(a)
                })
            {
                return Err("unsupported conditional cfg_attr attribute on function".into());
            }
            match item {
                Item::Mod(md) if ident_str(&md.ident) == "live" => {
                    if !allowed_live_mod_attrs(&md.attrs) {
                        return Err("unsupported conditional cfg attribute on mod live".into());
                    }
                    if seen_live_mod {
                        return Err("duplicate mod live declaration".into());
                    }
                    seen_live_mod = true;
                    let items: Vec<&Item> =
                        md.content.iter().flat_map(|(_, items)| items).collect();
                    // Reject unsupported or conditional bindings inside `mod live` (`#[cfg]`,
                    // `#[cfg_attr]`, `static`, non-`use super::*` imports, nested modules, etc.)
                    // so they can never shadow `live::ON` or liveness tables.
                    self.live_consts.clear();
                    for it in &items {
                        match it {
                            Item::Const(c) if !has_any_cfg(&c.attrs) => {
                                self.live_consts.insert(ident_str(&c.ident), None);
                            }
                            Item::Fn(f) if !has_any_cfg(&f.attrs) => {}
                            Item::Use(u) if !has_any_cfg(&u.attrs) && is_use_super_glob(u) => {}
                            _ => {
                                self.live_consts.clear();
                                return Err(
                                    "unsupported or conditional item inside mod live (only unconditional `use super::*;`, consts, and fns are supported)"
                                        .into(),
                                );
                            }
                        }
                    }
                    self.in_live = true;
                    let on_res = (|| -> R<bool> {
                        let mut found = None;
                        for it in &items {
                            if let Item::Const(c) = it
                                && ident_str(&c.ident) == "ON"
                            {
                                if found.is_some() {
                                    return Err("duplicate live::ON declaration".into());
                                }
                                found = Some(self.eval(&c.expr, &T::Bool)? != 0);
                            }
                        }
                        Ok(found.unwrap_or(false))
                    })();
                    self.live_consts.clear();
                    self.in_live = false;
                    let on = on_res?;
                    live_items = on.then_some(items);
                }
                Item::Mod(md) if ident_str(&md.ident) == "trace" && self.keep_pruned => {
                    self.trace_items = md.content.as_ref().map(|(_, items)| items.clone());
                }
                Item::Const(c) if ident_str(&c.ident) == "INIT_PRUNED" => {
                    self.pruned_checks |= !matches!(&*c.expr, SynExpr::Reference(r) if matches!(&*r.expr, SynExpr::Array(a) if a.elems.is_empty()));
                    init_pruned = Some(&*c.expr);
                }
                Item::Const(c) if ident_str(&c.ident) == "HAS_PRUNED_CHECKS" => {
                    self.pruned_checks |= self.eval(&c.expr, &T::Bool)? != 0;
                    self.collect_const(c)?;
                }
                Item::Fn(f) if pruned_slot(&ident_str(&f.sig.ident)) => {
                    self.pruned_checks = true;
                    if self.keep_pruned {
                        let sig = self.sig(f)?;
                        self.fns.insert(ident_str(&f.sig.ident), sig);
                    }
                }
                // the slots' dispatcher, which the steps of a model without per-slot steps call
                Item::Fn(f) if ident_str(&f.sig.ident) == "pruned" => {
                    if self.keep_pruned {
                        let sig = self.sig(f)?;
                        self.fns.insert(ident_str(&f.sig.ident), sig);
                    }
                }
                Item::Const(c)
                    if !pruned_check(&ident_str(&c.ident))
                        || (self.keep_pruned
                            && matches!(
                                ident_str(&c.ident).as_str(),
                                "PRUNED_PROPERTY" | "PRUNED_TRUNCATED"
                            )) =>
                {
                    self.collect_const(c)?
                }
                Item::Fn(f)
                    if !host_only(&f.attrs)
                        && !SKIP_FNS.contains(&ident_str(&f.sig.ident).as_str())
                        && !pruned_check(&ident_str(&f.sig.ident)) =>
                {
                    let sig = self.sig(f)?;
                    self.fns.insert(ident_str(&f.sig.ident), sig);
                }
                _ => {}
            }
        }
        if self.words == 0 {
            return Err("the model defines no W".into());
        }
        // after the flags its codes are built from
        if self.keep_pruned
            && let Some(e) = init_pruned
        {
            if has_any_cfg(expr_attrs(e)) {
                return Err("conditional cfg attribute in INIT_PRUNED is unsupported".into());
            }
            let SynExpr::Reference(r) = e else {
                return Err("INIT_PRUNED is not a slice".into());
            };
            if has_any_cfg(expr_attrs(&r.expr)) {
                return Err("conditional cfg attribute in INIT_PRUNED is unsupported".into());
            }
            let SynExpr::Array(a) = &*r.expr else {
                return Err("INIT_PRUNED is not a slice".into());
            };
            for c in &a.elems {
                let v = self.eval(c, &T::Int(Int::U32))?;
                self.init_pruned
                    .push(u32::try_from(v).map_err(|_| "an INIT_PRUNED code out of range")?);
            }
        }
        // after the constants and W, which the atoms' signatures and code read
        self.live = live_items.map(|items| LiveCode::collect(self, &items));
        Ok(())
    }

    fn collect_const(&mut self, c: &ItemConst) -> R<()> {
        let name = ident_str(&c.ident);
        if has_any_cfg(expr_attrs(&c.expr)) {
            return Err(format!(
                "conditional cfg attribute in {name} is unsupported"
            ));
        }
        match name.as_str() {
            // Init's states and the names live in the metadata, not the code
            "INIT" => {
                let words = |e: &SynExpr| -> R<Vec<u64>> {
                    if has_any_cfg(expr_attrs(e)) {
                        return Err("conditional cfg attribute in INIT is unsupported".into());
                    }
                    let SynExpr::Array(words) = e else {
                        return Err("an INIT state is not an array".into());
                    };
                    words
                        .elems
                        .iter()
                        .map(|w| {
                            u64::try_from(self.eval(w, &T::Int(Int::U64))?)
                                .map_err(|_| "INIT word out of range".into())
                        })
                        .collect()
                };
                let mut init = Vec::new();
                match &*c.expr {
                    SynExpr::Array(states) => {
                        for s in &states.elems {
                            init.extend(words(s)?);
                        }
                    }
                    // too many states to list, as runs `(first, step, n)`: the n states
                    // `first + i * step`, word by word with wrapping
                    SynExpr::Reference(r) => {
                        if has_any_cfg(expr_attrs(&r.expr)) {
                            return Err("conditional cfg attribute in INIT is unsupported".into());
                        }
                        let SynExpr::Array(runs) = &*r.expr else {
                            return Err("INIT is not an array of runs".into());
                        };
                        for run in &runs.elems {
                            if has_any_cfg(expr_attrs(run)) {
                                return Err(
                                    "conditional cfg attribute in INIT is unsupported".into()
                                );
                            }
                            let SynExpr::Tuple(t) = run else {
                                return Err("an INIT run is not a tuple".into());
                            };
                            let [first, step, n] = t.elems.iter().collect::<Vec<_>>()[..] else {
                                return Err("an INIT run is not (first, step, n)".into());
                            };
                            let (first, step) = (words(first)?, words(step)?);
                            let n = u64::try_from(self.eval(n, &T::Int(Int::U64))?)
                                .map_err(|_| "INIT run length out of range")?;
                            for i in 0..n {
                                init.extend(
                                    first
                                        .iter()
                                        .zip(&step)
                                        .map(|(a, d)| a.wrapping_add(d.wrapping_mul(i))),
                                );
                            }
                        }
                    }
                    _ => return Err("INIT is not an array".into()),
                }
                self.init.extend(init);
                return Ok(());
            }
            "INIT_AT" | "TLC_ACTION_IDS" => {
                let SynExpr::Reference(r) = &*c.expr else {
                    return Err(format!("{name} is not a slice"));
                };
                if has_any_cfg(expr_attrs(&r.expr)) {
                    return Err(format!(
                        "conditional cfg attribute in {name} is unsupported"
                    ));
                }
                let SynExpr::Array(a) = &*r.expr else {
                    return Err(format!("{name} is not a slice"));
                };
                for e in &a.elems {
                    let v = self.eval(e, &T::Int(Int::U32))?;
                    if name == "INIT_AT" {
                        &mut self.init_at
                    } else {
                        &mut self.tlc_action_ids
                    }
                    .push(u32::try_from(v).map_err(|_| format!("entry in {name} out of range"))?);
                }
                return Ok(());
            }
            "INIT_EVAL_ERROR" => {
                let SynExpr::Lit(syn::ExprLit {
                    lit: Lit::Str(s), ..
                }) = &*c.expr
                else {
                    return Err("INIT_EVAL_ERROR is not a string".into());
                };
                self.init_error = s.value();
                return Ok(());
            }
            "INIT_CONSTRAINT_ERROR" => {
                let SynExpr::Lit(syn::ExprLit {
                    lit: Lit::Str(s), ..
                }) = &*c.expr
                else {
                    return Err("INIT_CONSTRAINT_ERROR is not a string".into());
                };
                self.init_constraint_error = s.value();
                return Ok(());
            }
            "INVARIANT_NAMES" | "VAR_NAMES" | "SLOT_NAMES" => {
                if name == "INVARIANT_NAMES" {
                    let SynExpr::Reference(r) = &*c.expr else {
                        return Err("INVARIANT_NAMES is not a slice".into());
                    };
                    if has_any_cfg(expr_attrs(&r.expr)) {
                        return Err(
                            "conditional cfg attribute in INVARIANT_NAMES is unsupported".into(),
                        );
                    }
                    let SynExpr::Array(a) = &*r.expr else {
                        return Err("INVARIANT_NAMES is not a slice".into());
                    };
                    for e in &a.elems {
                        if has_any_cfg(expr_attrs(e)) {
                            return Err(
                                "conditional cfg attribute in INVARIANT_NAMES is unsupported"
                                    .into(),
                            );
                        }
                        let SynExpr::Lit(syn::ExprLit {
                            lit: Lit::Str(s), ..
                        }) = e
                        else {
                            return Err("an invariant name is not a string".into());
                        };
                        self.invariant_names.push(s.value());
                    }
                }
                return Ok(());
            }
            _ => {}
        }
        let ty = self.ty(&c.ty)?;
        let value = match &ty {
            T::Int(_) | T::Bool => Some(self.eval(&c.expr, &ty)?),
            _ => None,
        };
        if name == "W" {
            self.words = value
                .and_then(|v| u64::try_from(v).ok())
                .ok_or("W is not a word count")?;
        }
        self.consts.insert(name, ConstCx { ty, value });
        Ok(())
    }

    /// A constant's value of type `t`
    fn const_val(&self, e: &SynExpr, t: &Ty) -> R<ConstVal> {
        if has_any_cfg(expr_attrs(e)) {
            return Err("conditional cfg attribute in constant value is unsupported".into());
        }
        match (e, t) {
            (SynExpr::Array(a), Ty::Array(et, n)) => {
                if a.elems.len() as u64 != *n {
                    return Err("constant array length mismatch".into());
                }
                Ok(ConstVal::Array(
                    a.elems
                        .iter()
                        .map(|x| self.const_val(x, et))
                        .collect::<R<_>>()?,
                ))
            }
            (SynExpr::Repeat(r), Ty::Array(et, n)) => {
                let one = self.const_val(&r.expr, et)?;
                Ok(ConstVal::Array(vec![one; *n as usize]))
            }
            (SynExpr::Tuple(tu), Ty::Tuple(ts)) => Ok(ConstVal::Tuple(
                tu.elems
                    .iter()
                    .zip(ts)
                    .map(|(x, t)| self.const_val(x, t))
                    .collect::<R<_>>()?,
            )),
            (x, Ty::Int(i)) => Ok(ConstVal::Int(self.eval(x, &T::Int(*i))?)),
            (x, Ty::Bool) => Ok(ConstVal::Bool(self.eval(x, &T::Bool)? != 0)),
            _ => Err(format!("unsupported constant initializer for {t:?}")),
        }
    }

    fn sig(&self, f: &ItemFn) -> R<Sig> {
        let generic = f
            .sig
            .generics
            .params
            .iter()
            .any(|g| matches!(g, GenericParam::Type(t) if t.ident == "S"));
        // a trace decoder's visitor, which the lowering drops
        let visitor = self.in_trace
            && f.sig
                .generics
                .params
                .iter()
                .any(|g| matches!(g, GenericParam::Type(t) if t.ident == "V"));
        if f.sig.generics.params.len() > usize::from(generic) + usize::from(visitor) {
            return Err(format!("{}: unsupported generics", f.sig.ident));
        }
        let mut params = Vec::new();
        for a in &f.sig.inputs {
            let FnArg::Typed(pt) = a else {
                return Err(format!("{}: a method", f.sig.ident));
            };
            if has_any_cfg(&pt.attrs) {
                return Err("conditional cfg attribute on parameter is unsupported".into());
            }
            let t = match &*pt.ty {
                Type::Reference(r)
                    if visitor
                        && r.mutability.is_some()
                        && matches!(&*r.elem, Type::Path(p) if p.path.is_ident("V")) =>
                {
                    T::Params
                }
                // a slot's `pruned_<k>` takes its cursor as a slice, which the steps pass as
                // their `[u64; FAM]` or as `&[]` for a slot with no families
                Type::Reference(r)
                    if r.mutability.is_none()
                        && {
                            let fname = ident_str(&f.sig.ident);
                            fname == "pruned"
                                || pruned_slot(&fname)
                                || (self.in_trace && fname == "pruned_var")
                        }
                        && matches!(&*r.elem, Type::Slice(sl) if matches!(&*sl.elem, Type::Path(p) if p.path.is_ident("u64"))) =>
                {
                    let fam = match self.consts.get("FAM").and_then(|c| c.value) {
                        Some(n) => u64::try_from(n).map_err(|_| "FAM out of range")?,
                        None => 1,
                    };
                    T::Ref(
                        Box::new(T::Array(Box::new(T::Int(Int::U64)), fam.max(1))),
                        false,
                    )
                }
                t => self.ty(t)?,
            };
            params.push(match t.deref() {
                T::Params => ParamKind::Params,
                T::Sink => {
                    if !matches!(t, T::Ref(_, true)) {
                        return Err(format!("{}: the sink must be &mut", f.sig.ident));
                    }
                    ParamKind::Sink
                }
                _ => ParamKind::Kept(t),
            });
        }
        let ret = match &f.sig.output {
            ReturnType::Default => T::Unit,
            // a C-family function returns a copy, which would lose the reference's aliasing
            ReturnType::Type(_, t) => match self.ty(t)? {
                T::Ref(..) => return Err(format!("{}: returns a reference", f.sig.ident)),
                t => t,
            },
        };
        if params.contains(&ParamKind::Sink) != generic {
            return Err(format!("{}: a sink without `S: Sink`", f.sig.ident));
        }
        Ok(Sig { params, ret })
    }
}

fn quote_ty(t: &Type) -> String {
    quote::ToTokens::to_token_stream(t).to_string()
}

fn pat_name(p: &Pat) -> R<String> {
    match p {
        Pat::Ident(i) => Ok(ident_str(&i.ident)),
        Pat::Type(t) => pat_name(&t.pat),
        _ => Err("unsupported pattern".into()),
    }
}

/// Words that a C-family backend reserves or uses for its own names, which a local may not
/// keep; the IR's local names are safe in C, C++, CUDA and MSL alike
const RESERVED: &[&str] = &[
    "auto",
    "break",
    "case",
    "char",
    "const",
    "constant",
    "continue",
    "default",
    "device",
    "do",
    "double",
    "else",
    "enum",
    "extern",
    "float",
    "for",
    "goto",
    "half",
    "if",
    "inline",
    "int",
    "kernel",
    "long",
    "register",
    "restrict",
    "return",
    "short",
    "signed",
    "sizeof",
    "static",
    "struct",
    "switch",
    "template",
    "thread",
    "threadgroup",
    "typedef",
    "union",
    "unsigned",
    "void",
    "volatile",
    "while",
    "bool",
    "true",
    "false",
    "uint",
    "ulong",
    "uchar",
    "ushort",
    "array",
    "min",
    "max",
    "abs",
    "select",
    "all",
    "any",
    "clamp",
    "mix",
    "step",
    "sign",
    "popcount",
    "ctz",
    "clz",
    "as_type",
    "vec",
    "fragment",
    "vertex",
    "using",
    "namespace",
    "this",
    "new",
    "delete",
    "class",
    "private",
    "public",
    "protected",
    "operator",
    "friend",
    "virtual",
    "explicit",
    "mutable",
    "catch",
    "throw",
    "try",
    "typename",
    "static_cast",
    "const_cast",
    "dynamic_cast",
    "reinterpret_cast",
    "typeid",
    "wchar_t",
    "char8_t",
    "char16_t",
    "char32_t",
    "co_await",
    "co_return",
    "co_yield",
    "concept",
    "consteval",
    "constinit",
    "requires",
    "final",
    "override",
    "import",
    "module",
    "NULL",
    "_Alignas",
    "_Alignof",
    "_Atomic",
    "_Complex",
    "_Generic",
    "_Imaginary",
    "_Noreturn",
    "_Static_assert",
    "_Thread_local",
    "size_t",
    "ptrdiff_t",
    "and",
    "or",
    "not",
    "xor",
    "bitand",
    "bitor",
    "compl",
    "not_eq",
    "and_eq",
    "or_eq",
    "xor_eq",
    "asm",
    "export",
    "nullptr",
    "decltype",
    "alignas",
    "alignof",
    "constexpr",
    "static_assert",
    "noexcept",
    "thread_local",
    "metal",
    "State",
    "S",
    "W",
    "__global__",
    "__device__",
    "__host__",
    "__shared__",
    "__constant__",
    "threadIdx",
    "blockIdx",
    "blockDim",
    "gridDim",
    "warpSize",
    "_Bool",
    "inline_",
    "main",
];

/// Whether `name` is reserved by a C-family backend (C/C++/CUDA/MSL keyword, `ws_` helper
/// prefix, or `m_` global-constant prefix).
pub(crate) fn is_c_reserved(name: &str) -> bool {
    RESERVED.contains(&name) || name.starts_with("ws_") || name.starts_with("m_")
}

/// A name for `name` that no backend reserves: helpers start `ws_`, constants `m_`
fn safe_ident(name: &str) -> String {
    if name.starts_with("ws_") || name.starts_with("m_") {
        format!("v_{name}")
    } else if RESERVED.contains(&name) {
        format!("{name}_")
    } else {
        name.to_string()
    }
}

/// What a `break`, `continue` or `return` may cross
#[derive(Clone, Debug)]
enum Frame {
    /// The function body; `return` is a return
    Fn,
    /// An expression block or a statement-position labeled block: its own label, the Rust
    /// label it had, and the type of its value; a `break` to its Rust label exits it
    Value {
        label: Label,
        name: Option<String>,
        ret: T,
        /// `true` for statement-position `Stmt::Labeled` (exits carry `None`),
        /// `false` for expression-position `ExprKind::Block` (exits carry `Some(expr)`).
        stmt: bool,
    },
    /// A labeled block whose value is the enclosing function's or expression block's: a
    /// `break` to its label leaves that
    Tail(String),
    Loop,
    /// Inside a `match` / `switch` arm: bare `break` may not cross into an enclosing loop
    /// because C-family `break` would exit the `switch` instead.
    Switch,
}

/// One binding of a Rust name
#[derive(Clone, Debug)]
struct Binding {
    local: Local,
    ty: T,
}

/// The Rust names in scope in one function: the names each open block bound, innermost last,
/// and each name's bindings, innermost last, so a name resolves without scanning every
/// binding in scope, of which a generated model's liveness code has tens of thousands
struct Scopes {
    blocks: Vec<Vec<String>>,
    names: HashMap<String, Vec<Binding>>,
}

impl Default for Scopes {
    /// The function's own block, open
    fn default() -> Self {
        Self {
            blocks: vec![Vec::new()],
            names: HashMap::new(),
        }
    }
}

impl Scopes {
    /// The innermost binding of `n`
    fn get(&self, n: &str) -> Option<&Binding> {
        self.names.get(n).and_then(|bs| bs.last())
    }

    /// Binds `n` in the innermost block, shadowing any binding of it
    fn bind(&mut self, n: &str, b: Binding) {
        self.blocks.last_mut().unwrap().push(n.to_string());
        self.names.entry(n.to_string()).or_default().push(b);
    }

    /// Opens a block
    fn open(&mut self) {
        self.blocks.push(Vec::new());
    }

    /// Closes the innermost block, which unbinds what it bound
    fn close(&mut self) {
        for n in self.blocks.pop().unwrap() {
            // a block's bindings are the innermost of each name it bound
            if let Some(bs) = self.names.get_mut(&n) {
                bs.pop();
                if bs.is_empty() {
                    self.names.remove(&n);
                }
            }
        }
    }
}

/// Lowers one function. It runs twice: the first pass only infers the integer types of
/// untyped `let`s (`vars`), the second builds the IR with them
struct FnCx<'m> {
    m: &'m ModuleCx,
    scopes: Scopes,
    used: HashMap<String, u32>,
    /// Every local's name and type so far; the types of untyped ones are fixed at the end
    locals: Vec<(String, T)>,
    labels: u32,
    frames: Vec<Frame>,
    vars: Vec<Option<T>>,
    next_var: usize,
    infer: bool,
    /// Whether the function has a sink, which calls of sink functions pass on
    has_sink: bool,
}

impl<'m> FnCx<'m> {
    fn lower(m: &'m ModuleCx, f: &ItemFn, sig: &Sig) -> R<Func> {
        let name = ident_str(&f.sig.ident);
        let ctx = |e: String| format!("{name}: {e}");
        let mut vars = Vec::new();
        for infer in [true, false] {
            let mut cx = FnCx {
                m,
                scopes: Scopes::default(),
                used: HashMap::new(),
                locals: Vec::new(),
                labels: 0,
                frames: vec![Frame::Fn],
                vars: vars.clone(),
                next_var: 0,
                infer,
                has_sink: sig.sink(),
            };
            let mut params = Vec::new();
            for (a, k) in f.sig.inputs.iter().zip(&sig.params) {
                let FnArg::Typed(pt) = a else { continue };
                let n = pat_name(&pt.pat).map_err(ctx)?;
                match k {
                    ParamKind::Kept(t) => {
                        let local = cx.bind(&n, t.clone());
                        let pass = match t {
                            T::Ref(_, false) => Pass::Ref,
                            T::Ref(_, true) => Pass::RefMut,
                            _ => Pass::Value,
                        };
                        params.push(Param { local, pass });
                    }
                    ParamKind::Params => cx.bind_marker(&n, T::Params),
                    ParamKind::Sink => cx.bind_marker(&n, T::Ref(Box::new(T::Sink), true)),
                }
            }
            let body = cx.block_tail(&f.block, &sig.ret).map_err(ctx)?;
            if infer {
                vars = cx.vars;
                continue;
            }
            let locals = cx
                .locals
                .iter()
                .map(|(n, t)| {
                    Ok(LocalDecl {
                        name: n.clone(),
                        ty: m.lower_ty(&cx.resolve(t.clone()))?,
                    })
                })
                .collect::<R<Vec<_>>>()
                .map_err(ctx)?;
            return Ok(Func {
                name: ident_str(&f.sig.ident),
                params,
                sink: sig.sink(),
                ret: m.lower_ty(&sig.ret).map_err(ctx)?,
                locals,
                labels: cx.labels,
                body,
            });
        }
        unreachable!("the second pass returns")
    }

    fn lookup(&self, n: &str) -> Option<&Binding> {
        self.scopes.get(n)
    }

    /// A new local for a binding of `n`: Rust shadows freely, C forbids redeclaring in one
    /// scope and C++ resolves `T& t = t` to the new `t`, so every binding gets its own name
    fn bind(&mut self, n: &str, ty: T) -> Local {
        let local = self.fresh(n, ty.clone());
        self.scopes.bind(n, Binding { local, ty });
        local
    }

    /// A new local named after `n` that no source name resolves to, its C name unlike any
    /// other local's, a source `x_1` beside two `x` included
    fn fresh(&mut self, n: &str, ty: T) -> Local {
        let base = safe_ident(n);
        let mut name = base.clone();
        while self.used.contains_key(&name) {
            let c = self.used.get_mut(&base).unwrap();
            *c += 1;
            name = format!("{base}_{c}");
        }
        self.used.insert(name.clone(), 0);
        let local = Local(self.locals.len() as u32);
        self.locals.push((name, ty));
        local
    }

    /// Binds `n` to a parameter that has no local of its own (Params, the sink)
    fn bind_marker(&mut self, n: &str, ty: T) {
        self.scopes.bind(
            n,
            Binding {
                local: Local(u32::MAX),
                ty,
            },
        );
    }

    fn label(&mut self) -> Label {
        self.labels += 1;
        Label(self.labels - 1)
    }

    fn resolve(&self, t: T) -> T {
        match t {
            T::Var(id) => self.vars.get(id).cloned().flatten().unwrap_or(T::Var(id)),
            t => t,
        }
    }

    fn ir_ty(&self, t: &T) -> R<Ty> {
        self.m.lower_ty(&self.resolve(t.clone()))
    }

    /// Records that inference variable `id` has type `t`
    fn pin(&mut self, id: usize, t: &T) {
        if self.infer && matches!(t, T::Int(_)) {
            if self.vars.len() <= id {
                self.vars.resize(id + 1, None);
            }
            if self.vars[id].is_none() {
                self.vars[id] = Some(t.clone());
            }
        }
    }

    /// The type two operands share, pinning an inference variable to the other's type
    fn join(&mut self, a: &T, b: &T) -> R<T> {
        let (a, b) = (
            self.resolve(a.deref().clone()),
            self.resolve(b.deref().clone()),
        );
        Ok(match (&a, &b) {
            _ if a == b => a,
            (T::Lit, t) | (t, T::Lit) => t.clone(),
            (T::Var(id), t @ T::Int(_)) | (t @ T::Int(_), T::Var(id)) => {
                self.pin(*id, t);
                t.clone()
            }
            (T::Var(_), T::Var(_)) => a,
            _ if self.infer => a,
            _ => return Err(format!("mismatched operand types {a:?} and {b:?}")),
        })
    }

    /// `e` of type `have` as a value of type `want`
    fn coerce(&mut self, e: Expr, have: &T, want: &T) -> R<Expr> {
        let (h, w) = (
            self.resolve(have.deref().clone()),
            self.resolve(want.deref().clone()),
        );
        if h == w {
            return Ok(e);
        }
        match (&h, &w) {
            (T::Lit, T::Int(i)) => retype(e, *i),
            (T::Var(id), t @ T::Int(i)) => {
                self.pin(*id, t);
                Ok(if self.infer || e.ty == Ty::Int(*i) {
                    e
                } else {
                    cast(e, Ty::Int(*i))
                })
            }
            (T::Int(_), T::Var(id)) => {
                self.pin(*id, &h);
                Ok(e)
            }
            (T::Lit | T::Var(_), T::Lit | T::Var(_)) => Ok(e),
            (T::Tuple(ts), T::Unit) if ts.is_empty() => {
                if matches!(&e.kind, ExprKind::Tuple(v) if v.is_empty()) {
                    Ok(unit())
                } else {
                    let label = self.label();
                    Ok(Expr {
                        kind: ExprKind::Block {
                            label,
                            body: Block {
                                stmts: vec![
                                    Stmt::Expr(e),
                                    Stmt::Exit {
                                        label,
                                        value: Some(unit()),
                                    },
                                ],
                            },
                        },
                        ty: Ty::Unit,
                    })
                }
            }
            (T::Unit, T::Tuple(ts)) if ts.is_empty() => {
                let empty = Expr {
                    kind: ExprKind::Tuple(Vec::new()),
                    ty: Ty::Tuple(Vec::new()),
                };
                if matches!(&e.kind, ExprKind::Tuple(v) if v.is_empty()) {
                    Ok(empty)
                } else {
                    let label = self.label();
                    Ok(Expr {
                        kind: ExprKind::Block {
                            label,
                            body: Block {
                                stmts: vec![
                                    Stmt::Expr(e),
                                    Stmt::Exit {
                                        label,
                                        value: Some(empty),
                                    },
                                ],
                            },
                        },
                        ty: Ty::Tuple(Vec::new()),
                    })
                }
            }
            _ if self.infer => Ok(e),
            _ => Err(format!("{have:?} where {want:?} is expected")),
        }
    }

    /// The statement that makes `v` the value of the innermost expression block, or returns
    /// it from the function
    fn yield_(&self, v: Option<Expr>) -> Stmt {
        for f in self.frames.iter().rev() {
            match f {
                Frame::Fn => return Stmt::Return(v),
                Frame::Value { label, .. } => {
                    return Stmt::Exit {
                        label: *label,
                        value: v,
                    };
                }
                Frame::Tail(_) | Frame::Loop | Frame::Switch => {}
            }
        }
        Stmt::Return(v)
    }

    /// The type a value-yielding statement here gives back: the innermost expression
    /// block's, else the function's
    fn yield_ty(&self, fn_ret: &T) -> T {
        for f in self.frames.iter().rev() {
            if let Frame::Value { ret, .. } = f {
                return ret.clone();
            }
        }
        fn_ret.clone()
    }

    fn yield_is_stmt(&self) -> bool {
        for f in self.frames.iter().rev() {
            if let Frame::Value { stmt, .. } = f {
                return *stmt;
            }
        }
        false
    }

    fn enclosing_value_label(&self) -> Option<&str> {
        for f in self.frames.iter().rev() {
            match f {
                Frame::Value { name, .. } => return name.as_deref(),
                Frame::Fn => return None,
                Frame::Tail(l) => return Some(l.as_str()),
                Frame::Loop | Frame::Switch => {}
            }
        }
        None
    }

    fn inside_value_block(&self) -> bool {
        for f in self.frames.iter().rev() {
            match f {
                Frame::Value { stmt, .. } => return !*stmt,
                Frame::Fn => return false,
                Frame::Tail(_) | Frame::Loop | Frame::Switch => {}
            }
        }
        false
    }

    /// Lowers `b` as a function's or expression block's body whose value has type `ret`
    fn block_tail(&mut self, b: &SynBlock, ret: &T) -> R<Block> {
        self.scopes.open();
        let n = b.stmts.len();
        let mut out = Block::default();
        let yield_unit = *ret == T::Unit && self.inside_value_block();
        let mut yielded = false;
        for (i, s) in b.stmts.iter().enumerate() {
            match s {
                SynStmt::Expr(e, None) if i + 1 == n && (*ret != T::Unit || yield_unit) => {
                    self.tail(e, ret, &mut out)?;
                    yielded = true;
                }
                s => self.stmt(s, ret, &mut out)?,
            }
        }
        if yield_unit && !yielded {
            out.stmts.push(self.yield_(Some(unit())));
        }
        self.scopes.close();
        Ok(out)
    }

    /// Lowers `e`, the value of the enclosing function or expression block, as statements that
    /// yield it
    fn tail(&mut self, e: &SynExpr, ret: &T, out: &mut Block) -> R<()> {
        if has_any_cfg(expr_attrs(e)) {
            return Err("conditional cfg attribute on expression is unsupported".into());
        }
        match e {
            SynExpr::Paren(p) => self.tail(&p.expr, ret, out),
            SynExpr::Block(b) => {
                if let Some(l) = &b.label {
                    self.frames.push(Frame::Tail(l.name.ident.to_string()));
                }
                let body = self.block_tail(&b.block, ret);
                if b.label.is_some() {
                    self.frames.pop();
                }
                out.stmts.push(Stmt::Block(body?));
                Ok(())
            }
            SynExpr::If(i) if i.else_branch.is_some() => {
                let cond = self.cond(&i.cond)?;
                let then = self.block_tail(&i.then_branch, ret)?;
                let mut els = Block::default();
                self.tail(&i.else_branch.as_ref().unwrap().1, ret, &mut els)?;
                out.stmts.push(Stmt::If {
                    cond,
                    then,
                    els: Some(els),
                });
                Ok(())
            }
            SynExpr::If(i) if *ret == T::Unit => {
                let s = self.if_stmt(i, ret)?;
                out.stmts.push(s);
                if self.inside_value_block() {
                    out.stmts.push(self.yield_(Some(unit())));
                }
                Ok(())
            }
            SynExpr::While(_) if *ret == T::Unit => {
                self.stmt_expr(e, ret, out)?;
                if self.inside_value_block() {
                    out.stmts.push(self.yield_(Some(unit())));
                }
                Ok(())
            }
            SynExpr::Match(mt) if *ret == T::Unit && (self.m.in_trace || self.yield_is_stmt()) => {
                let s = if match_arms_all_diverge(mt, self.enclosing_value_label()) {
                    self.switch(mt, ret)?
                } else {
                    self.unit_switch(mt, ret)?
                };
                out.stmts.push(s);
                Ok(())
            }
            SynExpr::Match(mt) => {
                let s = self.switch(mt, ret)?;
                out.stmts.push(s);
                Ok(())
            }
            SynExpr::Return(_) | SynExpr::Continue(_) => self.stmt_expr(e, ret, out),
            SynExpr::Loop(lp) if !syn_block_has_bare_break(&lp.body) => self.stmt_expr(e, ret, out),
            SynExpr::Loop(_) if *ret == T::Unit => {
                self.stmt_expr(e, ret, out)?;
                out.stmts.push(self.yield_(Some(unit())));
                Ok(())
            }
            SynExpr::Break(br) if br.label.is_some() => self.stmt_expr(e, ret, out),
            // a trace decoder's arm, which yields nothing: its call is a statement
            e if self.m.in_trace && *ret == T::Unit => {
                self.stmt_expr(e, ret, out)?;
                if self.inside_value_block() {
                    out.stmts.push(self.yield_(Some(unit())));
                }
                Ok(())
            }
            e => {
                let (c, t) = self.expr(e, Some(ret))?;
                let c = self.coerce(c, &t, ret)?;
                out.stmts.push(self.yield_(Some(c)));
                Ok(())
            }
        }
    }

    fn cond(&mut self, e: &SynExpr) -> R<Expr> {
        let (c, ct) = self.expr(e, Some(&T::Bool))?;
        self.coerce(c, &ct, &T::Bool)
    }

    /// A `match` on an integer that yields nothing, as a switch whose arms each leave the
    /// labeled block around it, so none falls through
    fn unit_switch(&mut self, mt: &ExprMatch, fn_ret: &T) -> R<Stmt> {
        let label = self.label();
        let (c, ct) = self.expr(&mt.expr, None)?;
        let it = ct.int().ok_or("match on a non-integer")?;
        let mut arms = Vec::new();
        let mut has_default = false;
        let mut taken = std::collections::HashSet::new();
        for arm in &mt.arms {
            if has_any_cfg(&arm.attrs) {
                return Err("conditional cfg attribute on match arm is unsupported".into());
            }
            if arm.guard.is_some() {
                return Err("match guards are unsupported".into());
            }
            let mut cases = Vec::new();
            let mut default = false;
            arm_cases(&arm.pat, it, &mut cases, &mut default)?;
            cases.retain(|v| !has_default && taken.insert(*v));
            let reachable = !has_default && (default || !cases.is_empty());
            has_default |= default;
            let mut body = Block::default();
            self.scopes.open();
            // Because `unit_switch` wraps its `Switch` in a synthetic `Stmt::Labeled`, control
            // flow inside an arm may not cross that boundary via `return`, `break`, `continue`,
            // or an outer labeled `break 'done` (which `Interp` and C-family lambdas reject).
            self.frames.push(Frame::Value {
                label,
                name: None,
                ret: T::Unit,
                stmt: true,
            });
            let r = match &*arm.body {
                SynExpr::Block(b) if b.label.is_none() => {
                    self.block_unit(&b.block, fn_ret).map(|inner| body = inner)
                }
                e => self.stmt_expr(e, fn_ret, &mut body),
            };
            self.frames.pop();
            self.scopes.close();
            r?;
            body.stmts.push(Stmt::Exit { label, value: None });
            if reachable {
                arms.push(Arm {
                    cases,
                    default,
                    body,
                });
            }
        }
        if !has_default {
            return Err("match without a wildcard arm".into());
        }
        Ok(Stmt::Labeled {
            label,
            body: Block {
                stmts: vec![Stmt::Switch { scrutinee: c, arms }],
            },
        })
    }

    /// A `match` on an integer as a switch whose arms yield their values
    fn switch(&mut self, mt: &ExprMatch, ret: &T) -> R<Stmt> {
        let (c, ct) = self.expr(&mt.expr, None)?;
        let it = ct.int().ok_or("match on a non-integer")?;
        let mut arms = Vec::new();
        let mut has_default = false;
        let mut taken = std::collections::HashSet::new();
        for arm in &mt.arms {
            if has_any_cfg(&arm.attrs) {
                return Err("conditional cfg attribute on match arm is unsupported".into());
            }
            if arm.guard.is_some() {
                return Err("match guards are unsupported".into());
            }
            let mut cases = Vec::new();
            let mut default = false;
            arm_cases(&arm.pat, it, &mut cases, &mut default)?;
            // Rust takes the first arm that matches, C the arm whose case matches wherever
            // `default` stands, so a value an earlier arm takes, or any after a wildcard,
            // keeps no case (C also refuses a case twice)
            cases.retain(|v| !has_default && taken.insert(*v));
            let reachable = !has_default && (default || !cases.is_empty());
            has_default |= default;
            let mut body = Block::default();
            self.scopes.open();
            self.frames.push(Frame::Switch);
            let r = self.tail(&arm.body, ret, &mut body);
            self.frames.pop();
            self.scopes.close();
            r?;
            if reachable {
                arms.push(Arm {
                    cases,
                    default,
                    body,
                });
            }
        }
        if !has_default {
            return Err("match without a wildcard arm".into());
        }
        Ok(Stmt::Switch { scrutinee: c, arms })
    }

    fn stmt(&mut self, s: &SynStmt, fn_ret: &T, out: &mut Block) -> R<()> {
        match s {
            SynStmt::Local(l) => {
                if has_any_cfg(&l.attrs) {
                    return Err("conditional cfg attribute on statement is unsupported".into());
                }
                self.local(l, out)
            }
            SynStmt::Expr(e, _) => {
                if has_any_cfg(expr_attrs(e)) {
                    return Err("conditional cfg attribute on statement is unsupported".into());
                }
                self.stmt_expr(e, fn_ret, out)
            }
            SynStmt::Item(_) => Err("items inside a function are unsupported".into()),
            SynStmt::Macro(_) => Err("macros are unsupported".into()),
        }
    }

    fn new_var(&mut self) -> T {
        let id = self.next_var;
        self.next_var += 1;
        self.resolve(T::Var(id))
    }

    fn local(&mut self, l: &syn::Local, out: &mut Block) -> R<()> {
        let init = l.init.as_ref().ok_or("a let without a value")?;
        if init.diverge.is_some() {
            return Err("let-else is unsupported".into());
        }
        let (pat, ann) = match &l.pat {
            Pat::Type(pt) => (&*pt.pat, Some(self.m.ty(&pt.ty)?)),
            p => (p, None),
        };
        match pat {
            Pat::Ident(pi) => {
                let name = ident_str(&pi.ident);
                // `let t = &mut place;` binds a reference; `&` of a temporary binds its value,
                // as does `&` of a path that names a constant rather than a place.
                if let SynExpr::Reference(r) = strip_parens(&init.expr) {
                    if r.mutability.is_some() && !is_rust_place(&r.expr) {
                        return Err("mutable reference to a temporary is unsupported".into());
                    }
                    if is_rust_place(&r.expr)
                        && let (c, t) = self.expr(&r.expr, ann.as_ref().map(|a| a.deref()))?
                        && let Some(place) = try_place(&c)
                    {
                        let inner = t.deref().clone();
                        let local =
                            self.bind(&name, T::Ref(Box::new(inner), r.mutability.is_some()));
                        out.stmts.push(Stmt::LetRef {
                            local,
                            place,
                            mutable: r.mutability.is_some(),
                        });
                        return Ok(());
                    }
                }
                let value = match strip_parens(&init.expr) {
                    SynExpr::Reference(r) => &*r.expr,
                    e => e,
                };
                let want = ann.as_ref().map(|a| a.deref().clone());
                let (c, t) = self.expr(value, want.as_ref())?;
                let ty = match want {
                    Some(w) => w,
                    None => match self.resolve(t.deref().clone()) {
                        T::Lit | T::Var(_) => {
                            let v = self.new_var();
                            if let (T::Var(id), T::Var(src)) = (&v, t.deref()) {
                                // a copy of another untyped binding takes its type
                                if let Some(Some(st)) = self.vars.get(*src).cloned() {
                                    self.pin(*id, &st);
                                }
                            }
                            self.resolve(v)
                        }
                        t => t,
                    },
                };
                let c = self.coerce(c, &t, &ty)?;
                let local = self.bind(&name, ty);
                out.stmts.push(Stmt::Let { local, init: c });
                Ok(())
            }
            Pat::Tuple(pt)
                if ann.is_none()
                    && matches!(&*init.expr, SynExpr::Tuple(tu) if tu.elems.len() == pt.elems.len()) =>
            {
                // `let (a, b) = (x, y);` binds each name to its own value, all evaluated
                // before any name is bound
                let SynExpr::Tuple(tu) = &*init.expr else {
                    unreachable!("matched above")
                };
                let mut vals = Vec::new();
                for e in &tu.elems {
                    let (c, t) = self.expr(e, None)?;
                    let ty = match self.resolve(t.deref().clone()) {
                        T::Lit | T::Var(_) => self.new_var(),
                        t => t,
                    };
                    let c = self.coerce(c, &t, &ty)?;
                    vals.push((c, ty));
                }
                // every binding gets a fresh name, so no value reads a name bound here
                for (p, (c, ty)) in pt.elems.iter().zip(vals) {
                    let n = match p {
                        Pat::Ident(pi) => ident_str(&pi.ident),
                        Pat::Wild(_) => continue,
                        _ => return Err("nested tuple patterns are unsupported".into()),
                    };
                    let local = self.bind(&n, ty);
                    out.stmts.push(Stmt::Let { local, init: c });
                }
                Ok(())
            }
            Pat::Tuple(pt) => {
                let (c, t) = self.expr(&init.expr, ann.as_ref())?;
                if pt.elems.is_empty()
                    && (matches!(t.deref(), T::Unit)
                        || matches!(t.deref(), T::Tuple(ts) if ts.is_empty()))
                {
                    out.stmts.push(Stmt::Expr(c));
                    return Ok(());
                }
                let T::Tuple(ts) = t.deref().clone() else {
                    return Err("tuple pattern on a non-tuple".into());
                };
                if ts.len() != pt.elems.len() {
                    return Err("tuple pattern arity".into());
                }
                let whole = c.ty.clone();
                let tmp = self.bind("ws_tup", T::Tuple(ts.clone()));
                out.stmts.push(Stmt::Let {
                    local: tmp,
                    init: c,
                });
                for (j, (p, et)) in pt.elems.iter().zip(&ts).enumerate() {
                    let n = match p {
                        Pat::Ident(pi) => ident_str(&pi.ident),
                        Pat::Wild(_) => continue,
                        _ => return Err("nested tuple patterns are unsupported".into()),
                    };
                    let ir = self.ir_ty(et)?;
                    let local = self.bind(&n, et.clone());
                    out.stmts.push(Stmt::Let {
                        local,
                        init: Expr {
                            kind: ExprKind::Field(
                                Box::new(Expr {
                                    kind: ExprKind::Local(tmp),
                                    ty: whole.clone(),
                                }),
                                j as u32,
                            ),
                            ty: ir,
                        },
                    });
                }
                Ok(())
            }
            Pat::Wild(_) => {
                let (c, _) = self.expr(&init.expr, ann.as_ref())?;
                out.stmts.push(Stmt::Expr(c));
                Ok(())
            }
            _ => Err("unsupported let pattern".into()),
        }
    }

    fn stmt_expr(&mut self, e: &SynExpr, fn_ret: &T, out: &mut Block) -> R<()> {
        match e {
            // a statement-position `match`: if every arm diverges (returns or exits the
            // immediately enclosing labeled block), lower directly as a diverging `Stmt::Switch`
            // (no synthetic `Stmt::Labeled` wrapper); otherwise lower via `unit_switch`.
            SynExpr::Match(mt) => {
                let s = if match_arms_all_diverge(mt, self.enclosing_value_label()) {
                    let target_ret = self.yield_ty(fn_ret);
                    self.switch(mt, &target_ret)?
                } else {
                    self.unit_switch(mt, fn_ret)?
                };
                out.stmts.push(s);
                Ok(())
            }
            SynExpr::Assign(a) => {
                if !is_rust_place(&a.left) {
                    return Err("assignment to a temporary is unsupported".into());
                }
                let (l, lt) = self.expr(&a.left, None)?;
                let (r, rt) = self.expr(&a.right, Some(lt.deref()))?;
                let r = self.coerce(r, &rt, &lt)?;
                out.stmts.push(Stmt::Assign {
                    place: to_place(l)?,
                    value: r,
                });
                Ok(())
            }
            SynExpr::Binary(b) if is_compound(&b.op) => {
                if !is_rust_place(&b.left) {
                    return Err("assignment to a temporary is unsupported".into());
                }
                let (l, lt) = self.expr(&b.left, None)?;
                let op = compound_base(&b.op);
                let (v, _) = self.binop(&op, l.clone(), &lt, &b.right, Some(lt.deref()))?;
                let ExprKind::Binary(bop, read, r) = v.kind else {
                    return Err("a compound assignment that is not a binary operation".into());
                };
                // on integers Rust evaluates the right operand before the place, and the
                // place once though the assignment reads and writes it: when an index calls,
                // the right operand and every index are bound first, in that order
                let calls = try_place(&l).is_some_and(|p| p.any(&Expr::has_call));
                let r = if r.has_call() || (calls && !matches!(r.kind, ExprKind::Int(_))) {
                    self.temp(*r, out)?
                } else {
                    *r
                };
                let once = if calls {
                    self.once(l.clone(), out)?
                } else {
                    l.clone()
                };
                let read = if once == l {
                    *read
                } else if *read == l {
                    once.clone()
                } else {
                    return Err("a compound assignment to a converted place".into());
                };
                out.stmts.push(Stmt::Assign {
                    place: to_place(once)?,
                    value: bin(bop, read, r, v.ty),
                });
                Ok(())
            }
            SynExpr::If(i)
                if i.else_branch.is_none() && !self.m.keep_pruned && asks_pruned(&i.cond) =>
            {
                Ok(())
            }
            SynExpr::If(i) => {
                let s = self.if_stmt(i, fn_ret)?;
                out.stmts.push(s);
                Ok(())
            }
            SynExpr::While(w) => {
                if w.label.is_some() {
                    return Err("labeled loops are unsupported".into());
                }
                let cond = self.cond(&w.cond)?;
                let body = self.loop_body(&w.body, fn_ret)?;
                out.stmts.push(Stmt::While { cond, body });
                Ok(())
            }
            SynExpr::Loop(lp) => {
                if lp.label.is_some() {
                    return Err("labeled loops are unsupported".into());
                }
                let body = self.loop_body(&lp.body, fn_ret)?;
                out.stmts.push(Stmt::Loop { body });
                Ok(())
            }
            SynExpr::Block(b) if b.label.is_none() => {
                let body = self.block_unit(&b.block, fn_ret)?;
                out.stmts.push(Stmt::Block(body));
                Ok(())
            }
            SynExpr::Block(b) => {
                // a labeled block used as a statement
                let name = b.label.as_ref().unwrap().name.ident.to_string();
                let label = self.label();
                self.frames.push(Frame::Value {
                    label,
                    name: Some(name),
                    ret: T::Unit,
                    stmt: true,
                });
                let body = self.block_tail(&b.block, &T::Unit);
                self.frames.pop();
                out.stmts.push(Stmt::Labeled { label, body: body? });
                Ok(())
            }
            SynExpr::Break(br) => {
                if br.expr.is_some() && br.label.is_none() {
                    return Err("break with a value out of a loop is unsupported".into());
                }
                match &br.label {
                    None => {
                        self.check_loop("break")?;
                        out.stmts.push(Stmt::Break);
                    }
                    Some(l) => {
                        let label = l.ident.to_string();
                        self.label_target(&label)?;
                        let ret = self.yield_ty(fn_ret);
                        let v = match &br.expr {
                            Some(v) if ret == T::Unit => {
                                if !matches!(strip_parens(v), SynExpr::Tuple(t) if t.elems.is_empty())
                                {
                                    let (c, t) = self.expr(v, Some(&ret))?;
                                    if t != T::Unit {
                                        return Err(format!("{t:?} where Unit is expected"));
                                    }
                                    out.stmts.push(Stmt::Expr(c));
                                }
                                if self.yield_is_stmt() {
                                    None
                                } else {
                                    Some(unit())
                                }
                            }
                            Some(v) => {
                                let (c, t) = self.expr(v, Some(&ret))?;
                                Some(self.coerce(c, &t, &ret)?)
                            }
                            None => {
                                if ret == T::Unit && !self.yield_is_stmt() {
                                    Some(unit())
                                } else {
                                    None
                                }
                            }
                        };
                        out.stmts.push(self.yield_(v));
                    }
                }
                Ok(())
            }
            SynExpr::Continue(c) => {
                if c.label.is_some() {
                    return Err("labeled continue is unsupported".into());
                }
                self.check_loop("continue")?;
                out.stmts.push(Stmt::Continue);
                Ok(())
            }
            SynExpr::Return(r) => {
                if self.frames.iter().any(|f| matches!(f, Frame::Value { .. })) {
                    return Err("return inside a lowered block is unsupported".into());
                }
                let v = match &r.expr {
                    Some(v) => {
                        let (c, t) = self.expr(v, Some(fn_ret))?;
                        Some(self.coerce(c, &t, fn_ret)?)
                    }
                    None => None,
                };
                out.stmts.push(Stmt::Return(v));
                Ok(())
            }
            e => {
                let (c, _) = self.expr(e, None)?;
                out.stmts.push(Stmt::Expr(c));
                Ok(())
            }
        }
    }

    fn loop_body(&mut self, b: &SynBlock, fn_ret: &T) -> R<Block> {
        self.frames.push(Frame::Loop);
        let r = self.block_unit(b, fn_ret);
        self.frames.pop();
        r
    }

    fn block_unit(&mut self, b: &SynBlock, fn_ret: &T) -> R<Block> {
        self.scopes.open();
        let mut out = Block::default();
        let r = b
            .stmts
            .iter()
            .try_for_each(|s| self.stmt(s, fn_ret, &mut out));
        self.scopes.close();
        r.map(|_| out)
    }

    fn if_stmt(&mut self, i: &ExprIf, fn_ret: &T) -> R<Stmt> {
        let cond = self.cond(&i.cond)?;
        let then = self.block_unit(&i.then_branch, fn_ret)?;
        let els = match &i.else_branch {
            None => None,
            Some((_, e)) => Some(match &**e {
                SynExpr::If(ei) => Block {
                    stmts: vec![self.if_stmt(ei, fn_ret)?],
                },
                SynExpr::Block(b) => self.block_unit(&b.block, fn_ret)?,
                _ => return Err("unsupported else branch".into()),
            }),
        };
        Ok(Stmt::If { cond, then, els })
    }

    fn check_loop(&self, what: &str) -> R<()> {
        for f in self.frames.iter().rev() {
            match f {
                Frame::Loop => return Ok(()),
                Frame::Switch if what == "break" => {
                    return Err("break across a match into an enclosing loop is unsupported".into());
                }
                Frame::Value { .. } | Frame::Fn => break,
                Frame::Tail(_) | Frame::Switch => {}
            }
        }
        Err(format!("{what} outside a loop of its own block"))
    }

    /// Checks that a `break 'label` can reach its block: no function or other expression
    /// block lies between
    fn label_target(&self, label: &str) -> R<()> {
        for f in self.frames.iter().rev() {
            match f {
                Frame::Tail(l) if l == label => return Ok(()),
                Frame::Value { name: Some(l), .. } if l == label => return Ok(()),
                Frame::Value { .. } | Frame::Fn => break,
                Frame::Tail(_) | Frame::Loop | Frame::Switch => {}
            }
        }
        Err(format!(
            "break to 'label {label} that the lowering cannot reach"
        ))
    }

    /// An expression block of type `ret`, its statements built by `body`
    fn value_block(
        &mut self,
        name: Option<String>,
        ret: &T,
        body: impl FnOnce(&mut Self, &mut Block) -> R<()>,
    ) -> R<(Expr, T)> {
        let label = self.label();
        self.frames.push(Frame::Value {
            label,
            name,
            ret: ret.clone(),
            stmt: false,
        });
        self.scopes.open();
        let mut b = Block::default();
        let r = body(self, &mut b);
        self.scopes.close();
        self.frames.pop();
        r?;
        Ok((
            Expr {
                kind: ExprKind::Block { label, body: b },
                ty: self.ir_ty(ret)?,
            },
            ret.clone(),
        ))
    }

    fn expr(&mut self, e: &SynExpr, want: Option<&T>) -> R<(Expr, T)> {
        if has_any_cfg(expr_attrs(e)) {
            return Err("conditional cfg attribute on expression is unsupported".into());
        }
        let want = want.map(|w| self.resolve(w.clone()));
        let want = want.as_ref();
        match e {
            SynExpr::Lit(l) => match &l.lit {
                Lit::Int(i) => {
                    let v = lit_value(i)?;
                    match i.suffix() {
                        "" => match want.and_then(|w| w.int()) {
                            Some(t) => Ok((int_lit(t, v)?, T::Int(t))),
                            None => Ok((untyped(v), T::Lit)),
                        },
                        s => {
                            let t =
                                Int::from_rust(s).ok_or_else(|| format!("literal suffix {s}"))?;
                            Ok((int_lit(t, v)?, T::Int(t)))
                        }
                    }
                }
                Lit::Bool(b) => Ok((
                    Expr {
                        kind: ExprKind::Bool(b.value),
                        ty: Ty::Bool,
                    },
                    T::Bool,
                )),
                _ => Err("unsupported literal".into()),
            },
            SynExpr::Paren(p) => self.expr(&p.expr, want),
            SynExpr::Group(g) => self.expr(&g.expr, want),
            SynExpr::Path(p) => self.path(&p.path),
            SynExpr::Unary(u) => self.unary(u, want),
            SynExpr::Reference(r) => {
                if r.mutability.is_some() && !is_rust_place(&r.expr) {
                    return Err("mutable reference to a temporary value is unsupported".into());
                }
                let (c, t) = self.expr(&r.expr, want.map(|w| w.deref()))?;
                Ok((
                    c,
                    T::Ref(Box::new(t.deref().clone()), r.mutability.is_some()),
                ))
            }
            SynExpr::Cast(c) => {
                let to = self.m.ty(&c.ty)?;
                let T::Int(ti) = to else {
                    return Err("cast to a non-integer".into());
                };
                // a lone literal takes the cast's type, as Rust infers it:
                // `3000000000 as u64` is 3000000000
                if is_lone_lit(&c.expr) {
                    let (code, t) = self.expr(&c.expr, Some(&to))?;
                    return Ok((self.coerce(code, &t, &to)?, to));
                }
                // any other operand with no type of its own is an i32, as Rust infers it, and
                // the cast then converts it: `(1 << 8) as u8` is 0
                if is_untyped(&c.expr) {
                    let (code, _) = self.expr(&c.expr, Some(&T::Int(DEFAULT_INT)))?;
                    return Ok((cast_i32(code, ti)?, to));
                }
                let (code, from) = self.expr(&c.expr, None)?;
                let code = match self.resolve(from.deref().clone()) {
                    T::Int(_) | T::Bool => cast(code, Ty::Int(ti)),
                    T::Lit => cast_i32(code, ti)?,
                    // an untyped let whose type the cast cannot pin: in the infer pass it may
                    // still be pinned elsewhere
                    T::Var(_) => cast(code, Ty::Int(ti)),
                    t => return Err(format!("cast from {t:?}")),
                };
                Ok((code, to))
            }
            SynExpr::Binary(b) => {
                if is_compound(&b.op) {
                    return Err("compound assignment as a value".into());
                }
                self.binary(b, want)
            }
            SynExpr::Index(ix) => {
                let (a, at) = self.expr(&ix.expr, None)?;
                let (i, it) = self.expr(&ix.index, Some(&T::Int(Int::U64)))?;
                if let T::Var(id) = it.deref() {
                    self.pin(*id, &T::Int(Int::U64));
                }
                let i = match self.resolve(it.deref().clone()) {
                    T::Lit => retype(i, Int::U64)?,
                    _ => i,
                };
                let elem = match self.resolve(at.deref().clone()) {
                    T::Array(e, _) => *e,
                    t if self.infer => t,
                    t => return Err(format!("index into {t:?}")),
                };
                let ty = self.ir_ty(&elem)?;
                Ok((
                    Expr {
                        kind: ExprKind::Index(Box::new(a), Box::new(i)),
                        ty,
                    },
                    elem,
                ))
            }
            SynExpr::Field(f) => {
                let (b, bt) = self.expr(&f.base, None)?;
                let syn::Member::Unnamed(ix) = &f.member else {
                    return Err("named fields are unsupported".into());
                };
                let T::Tuple(ts) = bt.deref() else {
                    return Err("field of a non-tuple".into());
                };
                let t = ts
                    .get(ix.index as usize)
                    .cloned()
                    .ok_or("tuple field out of range")?;
                let ty = self.ir_ty(&t)?;
                Ok((
                    Expr {
                        kind: ExprKind::Field(Box::new(b), ix.index),
                        ty,
                    },
                    t,
                ))
            }
            SynExpr::MethodCall(mc) => self.method(mc, want),
            SynExpr::Call(c) => self.call(c),
            SynExpr::If(i) => self.if_value(i, want),
            SynExpr::Block(b) => self.block_value(b, want),
            SynExpr::Match(mt) => {
                let ret = want
                    .cloned()
                    .ok_or("a match value whose type the context does not give")?;
                self.value_block(None, &ret, |cx, b| {
                    let s = cx.switch(mt, &ret)?;
                    b.stmts.push(s);
                    Ok(())
                })
            }
            // the `&[]` cursor of a slot with no families, passed where `pruned_<k>` takes a
            // `[u64; FAM]` it never reads
            SynExpr::Array(a)
                if a.elems.is_empty()
                    && matches!(want.map(|w| w.deref()), Some(T::Array(e, n)) if *n > 0 && matches!(**e, T::Int(_))) =>
            {
                let t = want.expect("matched above").deref().clone();
                let T::Array(e, _) = &t else {
                    unreachable!("matched above")
                };
                let T::Int(i) = **e else {
                    unreachable!("matched above")
                };
                let ty = self.ir_ty(&t)?;
                Ok((
                    Expr {
                        kind: ExprKind::Fill(Box::new(int_lit(i, 0)?)),
                        ty,
                    },
                    t,
                ))
            }
            SynExpr::Array(a) => {
                let et = match want.map(|w| w.deref()) {
                    Some(T::Array(e, _)) => Some((**e).clone()),
                    _ => None,
                };
                let mut parts = Vec::new();
                let mut elem = et.clone();
                for x in &a.elems {
                    let (c, t) = self.expr(x, elem.as_ref())?;
                    let t = match &elem {
                        Some(e) => {
                            let c = self.coerce(c, &t, e)?;
                            parts.push(c);
                            e.clone()
                        }
                        None => {
                            parts.push(c);
                            t
                        }
                    };
                    elem = Some(t);
                }
                let t = T::Array(Box::new(elem.unwrap_or(T::Lit)), a.elems.len() as u64);
                let ty = self.ir_ty(&t)?;
                Ok((
                    Expr {
                        kind: ExprKind::Array(parts),
                        ty,
                    },
                    t,
                ))
            }
            SynExpr::Repeat(r) => {
                let n = u64::try_from(self.m.eval(&r.len, &T::Int(Int::U64))?)
                    .map_err(|_| "negative repeat length")?;
                let et = match want.map(|w| w.deref()) {
                    Some(T::Array(e, _)) => Some((**e).clone()),
                    _ => None,
                };
                let (c, ct) = self.expr(&r.expr, et.as_ref())?;
                let t = et.unwrap_or_else(|| ct.clone());
                let c = self.coerce(c, &ct, &t)?;
                let at = T::Array(Box::new(t), n);
                let ty = self.ir_ty(&at)?;
                Ok((
                    Expr {
                        kind: ExprKind::Fill(Box::new(c)),
                        ty,
                    },
                    at,
                ))
            }
            SynExpr::Macro(m) if m.mac.path.is_ident("matches") => self.matches(m),
            SynExpr::Tuple(tu) if tu.elems.is_empty() => Ok((unit(), T::Unit)),
            SynExpr::Tuple(tu) => {
                let ts = match want.map(|w| w.deref()) {
                    Some(T::Tuple(ts)) => ts.clone(),
                    // the elements' own types, when each has one
                    _ => {
                        let mut ts = Vec::new();
                        for x in &tu.elems {
                            match self.expr(x, None)?.1 {
                                T::Lit | T::Var(_) => {
                                    return Err(
                                        "a tuple whose type the context does not give".into()
                                    );
                                }
                                t => ts.push(t),
                            }
                        }
                        ts
                    }
                };
                let mut parts = Vec::new();
                for (x, t) in tu.elems.iter().zip(&ts) {
                    let (c, ct) = self.expr(x, Some(t))?;
                    parts.push(self.coerce(c, &ct, t)?);
                }
                let t = T::Tuple(ts);
                let ty = self.ir_ty(&t)?;
                Ok((
                    Expr {
                        kind: ExprKind::Tuple(parts),
                        ty,
                    },
                    t,
                ))
            }
            _ => Err(format!("unsupported expression {}", expr_kind(e))),
        }
    }

    /// `matches!(x, 1 | 2 | 5..=7)` over integer literal patterns
    fn matches(&mut self, m: &syn::ExprMacro) -> R<(Expr, T)> {
        use syn::parse::Parser;
        let parse = |input: syn::parse::ParseStream| -> syn::Result<(SynExpr, Pat)> {
            let e: SynExpr = input.parse()?;
            input.parse::<syn::Token![,]>()?;
            let p = Pat::parse_multi(input)?;
            Ok((e, p))
        };
        let (e, pat) = parse
            .parse2(m.mac.tokens.clone())
            .map_err(|e| format!("matches!: {e}"))?;
        let (c, t) = self.expr(&e, None)?;
        let it = t.int().ok_or("matches! on a non-integer")?;
        let tests = |x: &Expr| -> R<Expr> {
            let mut alts = Vec::new();
            pat_tests(&pat, it, x, &mut alts)?;
            alts.into_iter()
                .reduce(|a, b| bin(BinOp::Or, a, b, Ty::Bool))
                .ok_or_else(|| "matches! without a pattern".to_string())
        };
        if !c.has_call() {
            return Ok((tests(&c)?, T::Bool));
        }
        // the tests read the scrutinee once each, so one that calls is evaluated first, once
        self.value_block(None, &T::Bool, |s, b| {
            let x = s.temp(c, b)?;
            let test = tests(&x)?;
            b.stmts.push(s.yield_(Some(test)));
            Ok(())
        })
    }

    /// Binds integer or bool `e` to a new local ahead of the statement being built, so it is
    /// evaluated once, there
    fn temp(&mut self, e: Expr, out: &mut Block) -> R<Expr> {
        let t = match &e.ty {
            Ty::Int(i) => T::Int(*i),
            Ty::Bool => T::Bool,
            t => return Err(format!("a temporary of {t:?}")),
        };
        let ty = e.ty.clone();
        let local = self.fresh("ws_t", t);
        out.stmts.push(Stmt::Let { local, init: e });
        Ok(Expr {
            kind: ExprKind::Local(local),
            ty,
        })
    }

    /// Place expression `l` with each index bound to a temporary first, in the order Rust
    /// evaluates them, so reading and writing it evaluates each once, and an index that
    /// calls cannot change what an earlier one reads
    fn once(&mut self, l: Expr, out: &mut Block) -> R<Expr> {
        Ok(match l.kind {
            ExprKind::Index(a, i) => {
                let a = self.once(*a, out)?;
                let i = if matches!(i.kind, ExprKind::Int(_)) {
                    *i
                } else {
                    self.temp(*i, out)?
                };
                Expr {
                    kind: ExprKind::Index(Box::new(a), Box::new(i)),
                    ty: l.ty,
                }
            }
            ExprKind::Field(b, j) => Expr {
                kind: ExprKind::Field(Box::new(self.once(*b, out)?), j),
                ty: l.ty,
            },
            kind => Expr { kind, ty: l.ty },
        })
    }

    fn path(&mut self, p: &syn::Path) -> R<(Expr, T)> {
        let segs: Vec<String> = p.segments.iter().map(|s| ident_str(&s.ident)).collect();
        match segs.as_slice() {
            [n] => {
                if let Some(b) = self.lookup(n).cloned() {
                    let t = self.resolve(b.ty.clone());
                    if matches!(t.deref(), T::Sink | T::Params) {
                        return Ok((unit(), t));
                    }
                    let ty = self.ir_ty(&t)?;
                    return Ok((
                        Expr {
                            kind: ExprKind::Local(b.local),
                            ty,
                        },
                        t,
                    ));
                }
                if let Some(live_c) = self.m.live_consts.get(n.as_str()) {
                    return match live_c {
                        Some((expr, t)) => Ok((expr.clone(), t.clone())),
                        None => Err(format!(
                            "live::{n} is a liveness table, not a scalar constant"
                        )),
                    };
                }
                if let Some(c) = self.m.consts.get(n) {
                    let ty = self.ir_ty(&c.ty)?;
                    return Ok((
                        Expr {
                            kind: ExprKind::Const(n.clone()),
                            ty,
                        },
                        c.ty.clone(),
                    ));
                }
                Err(format!("unknown name {n}"))
            }
            [s, n] if s == "super" && (self.m.in_live || self.m.in_trace) => {
                if let Some(c) = self.m.consts.get(n) {
                    let ty = self.ir_ty(&c.ty)?;
                    return Ok((
                        Expr {
                            kind: ExprKind::Const(n.clone()),
                            ty,
                        },
                        c.ty.clone(),
                    ));
                }
                Err(format!("unknown constant super::{n}"))
            }
            // a sink that asks for the checks on pruned successors, as every lowered one that
            // keeps them does
            [s, which] if s == "S" && which == "PRUNED" && self.m.keep_pruned => Ok((
                Expr {
                    kind: ExprKind::Bool(true),
                    ty: Ty::Bool,
                },
                T::Bool,
            )),
            [t, which] => {
                let i = Int::from_rust(t).ok_or_else(|| format!("unknown path {t}::{which}"))?;
                let v = match which.as_str() {
                    "MAX" => i.max().unwrap_or(-1),
                    "MIN" => i.min(),
                    _ => return Err(format!("unknown path {t}::{which}")),
                };
                Ok((int_lit(i, v)?, T::Int(i)))
            }
            _ => Err("unsupported path".into()),
        }
    }

    fn unary(&mut self, u: &syn::ExprUnary, want: Option<&T>) -> R<(Expr, T)> {
        match u.op {
            SynUn::Deref(_) => {
                let (c, t) = self.expr(&u.expr, None)?;
                Ok((c, t.deref().clone()))
            }
            SynUn::Not(_) => {
                let (c, t) = self.expr(&u.expr, want)?;
                match self.resolve(t.deref().clone()) {
                    T::Bool => Ok((un(UnOp::Not, c), T::Bool)),
                    T::Lit => match want.and_then(|w| w.int()) {
                        Some(i) => Ok((un(UnOp::BitNot, retype(c, i)?), T::Int(i))),
                        None => Err(
                            "bitwise not of a literal whose type the context does not give".into(),
                        ),
                    },
                    t @ (T::Int(_) | T::Var(_)) => Ok((un(UnOp::BitNot, c), t)),
                    t => Err(format!("not of {t:?}")),
                }
            }
            SynUn::Neg(_) => {
                // a negated literal is one literal, so the most negative value stays exact
                if let SynExpr::Lit(syn::ExprLit {
                    lit: Lit::Int(li), ..
                }) = &*u.expr
                {
                    let v = lit_value(li)?.wrapping_neg();
                    let t = match li.suffix() {
                        "" => want.and_then(|w| w.int()),
                        s => Some(Int::from_rust(s).ok_or_else(|| format!("literal suffix {s}"))?),
                    };
                    return match t {
                        Some(t) => Ok((int_lit(t, v)?, T::Int(t))),
                        None => Ok((untyped(v), T::Lit)),
                    };
                }
                let (c, t) = self.expr(&u.expr, want)?;
                match self.resolve(t.deref().clone()) {
                    T::Int(i) if i.signed() => Ok((un(UnOp::Neg, c), T::Int(i))),
                    t @ (T::Lit | T::Var(_)) => Ok((un(UnOp::Neg, c), t)),
                    t => Err(format!("negation of {t:?}")),
                }
            }
            _ => Err("unsupported unary operator".into()),
        }
    }

    fn binary(&mut self, b: &syn::ExprBinary, want: Option<&T>) -> R<(Expr, T)> {
        match b.op {
            SynBin::And(_) | SynBin::Or(_) => {
                let l = self.cond(&b.left)?;
                let r = self.cond(&b.right)?;
                let op = if matches!(b.op, SynBin::And(_)) {
                    BinOp::And
                } else {
                    BinOp::Or
                };
                Ok((bin(op, l, r, Ty::Bool), T::Bool))
            }
            SynBin::Eq(_)
            | SynBin::Ne(_)
            | SynBin::Lt(_)
            | SynBin::Le(_)
            | SynBin::Gt(_)
            | SynBin::Ge(_) => {
                let (l, r, _) = self.operands(&b.left, &b.right, None)?;
                let op = match b.op {
                    SynBin::Eq(_) => BinOp::Eq,
                    SynBin::Ne(_) => BinOp::Ne,
                    SynBin::Lt(_) => BinOp::Lt,
                    SynBin::Le(_) => BinOp::Le,
                    SynBin::Gt(_) => BinOp::Gt,
                    _ => BinOp::Ge,
                };
                Ok((bin(op, l, r, Ty::Bool), T::Bool))
            }
            _ => {
                if is_untyped(&b.left) && !is_untyped(&b.right) && !is_shift(&b.op) {
                    // type the literal side from the other
                    let (r, rt) = self.expr(&b.right, want)?;
                    let (l, lt) = self.expr(&b.left, Some(rt.deref()))?;
                    let t = self.join(&lt, &rt)?;
                    return self.arith(&b.op, l, &lt, r, &rt, &t);
                }
                let (l, lt) = self.expr(&b.left, want)?;
                self.binop(&b.op, l, &lt, &b.right, want)
            }
        }
    }

    /// Lowers both operands of a comparison to one type
    fn operands(&mut self, l: &SynExpr, r: &SynExpr, want: Option<&T>) -> R<(Expr, Expr, T)> {
        let (lc, lt, rc, rt) = if is_untyped(l) && !is_untyped(r) {
            let (rc, rt) = self.expr(r, want)?;
            let (lc, lt) = self.expr(l, Some(rt.deref()))?;
            (lc, lt, rc, rt)
        } else {
            let (lc, lt) = self.expr(l, want)?;
            let (rc, rt) = self.expr(r, Some(lt.deref()))?;
            (lc, lt, rc, rt)
        };
        let t = self.join(&lt, &rt)?;
        let rc = self.coerce(rc, &rt, &t)?;
        let lc = self.coerce(lc, &lt, &t)?;
        Ok((lc, rc, t))
    }

    /// `l op r` where `l` is already lowered
    fn binop(
        &mut self,
        op: &SynBin,
        l: Expr,
        lt: &T,
        r: &SynExpr,
        want: Option<&T>,
    ) -> R<(Expr, T)> {
        if is_shift(op) {
            let (rc, rt) = self.expr(r, None)?;
            // the amount keeps its own type; an untyped one is a u32, as Rust's Shl<u32>
            let rc = match self.resolve(rt.deref().clone()) {
                T::Lit => retype(rc, Int::U32)?,
                _ => rc,
            };
            let t = match self.resolve(lt.deref().clone()) {
                T::Lit => want.cloned().unwrap_or(T::Lit),
                t => t,
            };
            let lc = self.coerce(l, lt, &t)?;
            let ty = lc.ty.clone();
            let bop = if matches!(op, SynBin::Shr(_)) {
                BinOp::Shr
            } else {
                BinOp::Shl
            };
            return Ok((bin(bop, lc, rc, ty), t));
        }
        let want_r = match self.resolve(lt.deref().clone()) {
            T::Lit => want.cloned(),
            t => Some(t),
        };
        let (rc, rt) = self.expr(r, want_r.as_ref())?;
        let t = self.join(lt, &rt)?;
        self.arith(op, l, lt, rc, &rt, &t)
    }

    fn arith(&mut self, op: &SynBin, l: Expr, lt: &T, r: Expr, rt: &T, t: &T) -> R<(Expr, T)> {
        let t = self.resolve(t.deref().clone());
        let l = self.coerce(l, lt, &t)?;
        let r = self.coerce(r, rt, &t)?;
        let bop = match op {
            SynBin::Add(_) => BinOp::Add,
            SynBin::Sub(_) => BinOp::Sub,
            SynBin::Mul(_) => BinOp::Mul,
            SynBin::Div(_) => BinOp::Div,
            SynBin::Rem(_) => BinOp::Rem,
            SynBin::BitAnd(_) => BinOp::BitAnd,
            SynBin::BitOr(_) => BinOp::BitOr,
            SynBin::BitXor(_) => BinOp::BitXor,
            _ => return Err("unsupported binary operator".into()),
        };
        let ty = match &t {
            T::Bool => Ty::Bool,
            t => self.ir_ty(t)?,
        };
        Ok((bin(bop, l, r, ty), t))
    }

    /// A trace decoder's call on its visitor, as a `Visit*` host call; a string it names
    /// becomes its index in the module's strings
    fn visit_call(&mut self, mc: &syn::ExprMethodCall) -> R<(Expr, T)> {
        let name = mc.method.to_string();
        let u32_lit = |n: u32| Expr {
            kind: ExprKind::Int(i128::from(n)),
            ty: Ty::Int(Int::U32),
        };
        let string = |e: Option<&SynExpr>| -> R<Expr> {
            let Some(SynExpr::Lit(syn::ExprLit {
                lit: Lit::Str(s), ..
            })) = e
            else {
                return Err(format!("v.{name} of no string literal"));
            };
            let mut strings = self.m.strings.borrow_mut();
            let k = match strings.iter().position(|x| *x == s.value()) {
                Some(k) => k,
                None => {
                    strings.push(s.value());
                    strings.len() - 1
                }
            };
            Ok(u32_lit(u32::try_from(k).map_err(|_| "too many strings")?))
        };
        let arg = mc.args.first();
        let (f, args) = match (name.as_str(), mc.args.len()) {
            ("int", 1) => {
                let want = T::Int(Int::I64);
                let (c, t) = self.expr(&mc.args[0], Some(&want))?;
                (HostFn::VisitInt, vec![self.coerce(c, &t, &want)?])
            }
            ("boolean", 1) => {
                let (c, _) = self.expr(&mc.args[0], Some(&T::Bool))?;
                (HostFn::VisitBool, vec![c])
            }
            ("string", 1) => (HostFn::VisitString, vec![string(arg)?]),
            ("model_value", 1) => (HostFn::VisitModelValue, vec![string(arg)?]),
            ("field", 1) => (HostFn::VisitField, vec![string(arg)?]),
            ("open", 1) => match arg {
                Some(SynExpr::Path(p)) => (HostFn::VisitOpen, vec![u32_lit(kind_code(&p.path)?)]),
                _ => return Err("v.open of no kind".into()),
            },
            ("close", 0) => (HostFn::VisitClose, vec![]),
            ("handle", 1) => {
                let want = T::Int(Int::U32);
                let (c, t) = self.expr(&mc.args[0], Some(&want))?;
                (HostFn::VisitHandle, vec![self.coerce(c, &t, &want)?])
            }
            _ => return Err(format!("unknown visitor call {name}")),
        };
        Ok((
            Expr {
                kind: ExprKind::Host(f, args),
                ty: Ty::Unit,
            },
            T::Unit,
        ))
    }

    fn method(&mut self, mc: &syn::ExprMethodCall, want: Option<&T>) -> R<(Expr, T)> {
        let name = mc.method.to_string();
        if let SynExpr::Path(p) = &*mc.receiver
            && let Some(b) = ident_of(&p.path).and_then(|n| self.lookup(&n).cloned())
            && *b.ty.deref() == T::Sink
        {
            let call = match (name.as_str(), mc.args.len()) {
                ("generated", 0) => SinkCall::Generated,
                ("overflow", 0) => SinkCall::Overflow,
                ("emit", 1) => SinkCall::Emit(Box::new(self.expr(&mc.args[0], None)?.0)),
                ("pruned", 1) if self.m.keep_pruned => {
                    let u = T::Int(Int::U32);
                    let (c, t) = self.expr(&mc.args[0], Some(&u))?;
                    SinkCall::Pruned(Box::new(self.coerce(c, &t, &u)?))
                }
                _ => return Err(format!("unknown sink call {name}")),
            };
            return Ok((
                Expr {
                    kind: ExprKind::Sink(call),
                    ty: Ty::Unit,
                },
                T::Unit,
            ));
        }
        if self.m.in_trace
            && let SynExpr::Path(p) = &*mc.receiver
            && let Some(b) = ident_of(&p.path).and_then(|n| self.lookup(&n).cloned())
            && *b.ty.deref() == T::Params
        {
            return self.visit_call(mc);
        }
        let (rc, rt) = if is_untyped(&mc.receiver) && mc.args.len() == 1 {
            // `5.rem_euclid(x)`: the literal takes the argument's type
            let (_, at) = self.expr(&mc.args[0], None)?;
            self.expr(&mc.receiver, Some(at.deref()))?
        } else {
            self.expr(&mc.receiver, want)?
        };
        let t = self.resolve(rt.deref().clone());
        let rc = match (&t, want.and_then(|w| w.int())) {
            (T::Lit, Some(i)) => retype(rc, i)?,
            (T::Lit, None) => retype(rc, DEFAULT_INT)?,
            _ => rc,
        };
        let t = match t {
            T::Lit => T::Int(rc.ty.int().unwrap_or(DEFAULT_INT)),
            t => t,
        };
        let ty = rc.ty.clone();
        let arg = |cx: &mut Self, i: usize| -> R<Expr> {
            let (c, at) = cx.expr(&mc.args[i], Some(&t))?;
            cx.coerce(c, &at, &t)
        };
        let call = |k: Intrinsic, args: Vec<Expr>, ty: Ty| Expr {
            kind: ExprKind::Intrinsic(k, args),
            ty,
        };
        let u32_res =
            |k: Intrinsic, rc: Expr| (call(k, vec![rc], Ty::Int(Int::U32)), T::Int(Int::U32));
        Ok(match (name.as_str(), mc.args.len()) {
            ("wrapping_add", 1) => (bin(BinOp::Add, rc, arg(self, 0)?, ty), t),
            ("wrapping_sub", 1) => (bin(BinOp::Sub, rc, arg(self, 0)?, ty), t),
            ("wrapping_mul", 1) => (bin(BinOp::Mul, rc, arg(self, 0)?, ty), t),
            ("wrapping_neg", 0) => (un(UnOp::Neg, rc), t),
            ("wrapping_shl" | "wrapping_shr", 1) => {
                let (c, ct) = self.expr(&mc.args[0], Some(&T::Int(Int::U32)))?;
                let c = self.coerce(c, &ct, &T::Int(Int::U32))?;
                let k = if name == "wrapping_shl" {
                    Intrinsic::WrappingShl
                } else {
                    Intrinsic::WrappingShr
                };
                (call(k, vec![rc, c], ty), t)
            }
            // wraps at the most negative value, as Rust's release builds do
            ("abs" | "wrapping_abs", 0) => (call(Intrinsic::Abs, vec![rc], ty), t),
            ("div_euclid", 1) => {
                let a = arg(self, 0)?;
                (call(Intrinsic::DivEuclid, vec![rc, a], ty), t)
            }
            ("rem_euclid", 1) => {
                let a = arg(self, 0)?;
                (call(Intrinsic::RemEuclid, vec![rc, a], ty), t)
            }
            ("min", 1) => {
                let a = arg(self, 0)?;
                (call(Intrinsic::Min, vec![rc, a], ty), t)
            }
            ("max", 1) => {
                let a = arg(self, 0)?;
                (call(Intrinsic::Max, vec![rc, a], ty), t)
            }
            ("count_ones", 0) => u32_res(Intrinsic::CountOnes, rc),
            ("trailing_zeros", 0) => u32_res(Intrinsic::TrailingZeros, rc),
            ("leading_zeros", 0) => u32_res(Intrinsic::LeadingZeros, rc),
            ("reverse_bits", 0) => (call(Intrinsic::ReverseBits, vec![rc], ty), t),
            ("len", 0) => match t {
                T::Array(_, n) => (int_lit(Int::U64, i128::from(n))?, T::Int(Int::U64)),
                _ if self.infer => (int_lit(Int::U64, 0)?, T::Int(Int::U64)),
                _ => return Err("len of a non-array".into()),
            },
            _ => return Err(format!("unsupported method {name}")),
        })
    }

    fn call(&mut self, c: &syn::ExprCall) -> R<(Expr, T)> {
        let SynExpr::Path(p) = &*c.func else {
            return Err("call of a non-path".into());
        };
        if let Some(f) = host_fn(&p.path) {
            return self.host_call(f, c);
        }
        if let Some(f) = arena_fn(&p.path) {
            return self.arena_call(f?, c);
        }
        let (name, sig) = if let Some(ident) = ident_of(&p.path) {
            if self.lookup(&ident).is_some() {
                return Err(format!("{ident} is a local variable, not a function"));
            }
            if let Some(live_f) = self.m.live_fns.get(&ident) {
                match live_f {
                    Some((ir_name, sig)) => (ir_name.clone(), sig.clone()),
                    None => return Err(format!("live::{ident} was not lowered for this model")),
                }
            } else if self.m.live_consts.contains_key(&ident) {
                return Err(format!("live::{ident} is a constant, not a function"));
            } else if let Some(sig) = self.m.trace_fns.get(&ident) {
                (ident, sig.clone())
            } else {
                let sig = self
                    .m
                    .fns
                    .get(&ident)
                    .cloned()
                    .ok_or_else(|| format!("call of unknown function {ident}"))?;
                (ident, sig)
            }
        } else {
            let segs: Vec<String> = p
                .path
                .segments
                .iter()
                .map(|s| ident_str(&s.ident))
                .collect();
            let [s, n] = segs.as_slice() else {
                return Err("call of a qualified path".into());
            };
            if s != "super" || !(self.m.in_live || self.m.in_trace) {
                return Err("call of a qualified path".into());
            }
            let sig = self
                .m
                .fns
                .get(n)
                .cloned()
                .ok_or_else(|| format!("call of unknown function super::{n}"))?;
            (n.clone(), sig)
        };
        if sig.params.len() != c.args.len() {
            return Err(format!("{name}: argument count"));
        }
        if sig.sink() && !self.has_sink {
            return Err(format!("{name}: a sink call from a function without one"));
        }
        let mut args = Vec::new();
        for (a, k) in c.args.iter().zip(&sig.params) {
            let ParamKind::Kept(pt) = k else { continue };
            let (code, at) = self.expr(a, Some(pt.deref()))?;
            let code = self.coerce(code, &at, pt.deref())?;
            args.push(match pt {
                T::Ref(_, true) => {
                    if is_mut_snapshot_ref(a) {
                        return Err(format!(
                            "{name}: mutable reference to a temporary value is unsupported"
                        ));
                    }
                    Arg::Place(to_place(code)?)
                }
                T::Ref(_, false) => match try_place(&code) {
                    Some(p) if !is_snapshot_ref(a) => Arg::Place(p),
                    _ => Arg::Value(code),
                },
                _ => Arg::Value(code),
            });
        }
        let ty = self.ir_ty(&sig.ret)?;
        Ok((
            Expr {
                kind: ExprKind::Call {
                    func: name,
                    args,
                    sink: sig.sink(),
                },
                ty,
            },
            sig.ret,
        ))
    }

    /// A call of the checker's runtime, `rt::name(..)`
    fn host_call(&mut self, f: HostFn, c: &syn::ExprCall) -> R<(Expr, T)> {
        let (params, ret) = f.sig();
        if params.len() != c.args.len() {
            return Err(format!("rt::{}: argument count", f.name()));
        }
        let mut args = Vec::new();
        for (a, pt) in c.args.iter().zip(&params) {
            let pt = match pt {
                Ty::Bool => T::Bool,
                Ty::Int(i) => T::Int(*i),
                _ => unreachable!("the runtime takes integers and booleans"),
            };
            let (code, at) = self.expr(a, Some(&pt))?;
            args.push(self.coerce(code, &at, &pt)?);
        }
        let t = match &ret {
            Ty::Bool => T::Bool,
            Ty::Int(i) => T::Int(*i),
            _ => unreachable!("the runtime returns integers and booleans"),
        };
        Ok((
            Expr {
                kind: ExprKind::Host(f, args),
                ty: ret,
            },
            t,
        ))
    }

    /// A call into the arena, `gm::name(..)` as [`arena::desugar`] leaves it
    fn arena_call(&mut self, f: ArenaFn, c: &syn::ExprCall) -> R<(Expr, T)> {
        let (params, ret) = f.sig();
        if params.len() != c.args.len() {
            return Err(format!("gm::{}: argument count", f.name()));
        }
        let mut args = Vec::new();
        for (a, pt) in c.args.iter().zip(&params) {
            let pt = t_of(pt);
            let (code, at) = self.expr(a, Some(&pt))?;
            args.push(self.coerce(code, &at, &pt)?);
        }
        Ok((
            Expr {
                kind: ExprKind::Arena(f, args),
                ty: ret.clone(),
            },
            t_of(&ret),
        ))
    }

    fn if_value(&mut self, i: &ExprIf, want: Option<&T>) -> R<(Expr, T)> {
        let Some((_, els)) = &i.else_branch else {
            return Err("if without else as a value".into());
        };
        // a branch that is one expression becomes a conditional expression
        if let (Some(a), Some(b)) = (sole_expr(&i.then_branch), sole_else(els)) {
            let c = self.cond(&i.cond)?;
            let (x, y, t) = self.operands(a, b, want)?;
            let ty = x.ty.clone();
            return Ok((
                Expr {
                    kind: ExprKind::Select(Box::new(c), Box::new(x), Box::new(y)),
                    ty,
                },
                t,
            ));
        }
        let ret = want
            .cloned()
            .ok_or("an if value whose type the context does not give")?;
        let block = SynBlock {
            brace_token: Default::default(),
            stmts: vec![SynStmt::Expr(SynExpr::If(i.clone()), None)],
        };
        self.value_block(None, &ret, |cx, b| {
            let inner = cx.block_tail(&block, &ret)?;
            b.stmts.extend(inner.stmts);
            Ok(())
        })
    }

    fn block_value(&mut self, b: &ExprBlock, want: Option<&T>) -> R<(Expr, T)> {
        if b.label.is_none()
            && let Some(e) = sole_expr(&b.block)
        {
            return self.expr(e, want);
        }
        let ret = want
            .cloned()
            .ok_or("a block value whose type the context does not give")?;
        let name = b.label.as_ref().map(|l| l.name.ident.to_string());
        self.value_block(name, &ret, |cx, out| {
            let inner = cx.block_tail(&b.block, &ret)?;
            out.stmts.extend(inner.stmts);
            Ok(())
        })
    }
}

fn unit() -> Expr {
    Expr {
        kind: ExprKind::Tuple(Vec::new()),
        ty: Ty::Unit,
    }
}

fn un(op: UnOp, e: Expr) -> Expr {
    let ty = e.ty.clone();
    Expr {
        kind: ExprKind::Unary(op, Box::new(e)),
        ty,
    }
}

fn bin(op: BinOp, l: Expr, r: Expr, ty: Ty) -> Expr {
    Expr {
        kind: ExprKind::Binary(op, Box::new(l), Box::new(r)),
        ty,
    }
}

fn cast(e: Expr, to: Ty) -> Expr {
    if e.ty == to {
        return e;
    }
    Expr {
        kind: ExprKind::Cast(Box::new(e)),
        ty: to,
    }
}

/// `e`, an expression with no type of its own, as the i32 Rust infers it, converted to `to`;
/// a literal converts here
fn cast_i32(e: Expr, to: Int) -> R<Expr> {
    let e = retype(e, DEFAULT_INT)?;
    match e.kind {
        ExprKind::Int(v) => int_lit(to, to.wrap(v)),
        _ => Ok(cast(e, Ty::Int(to))),
    }
}

/// A literal of type `t`
fn int_lit(t: Int, v: i128) -> R<Expr> {
    if !t.holds(v) && !(t == Int::U128 && v < 0) {
        return Err(format!("literal {v} is out of range for {t:?}"));
    }
    Ok(Expr {
        kind: ExprKind::Int(v),
        ty: Ty::Int(t),
    })
}

/// An unsuffixed literal before its context types it
fn untyped(v: i128) -> Expr {
    Expr {
        kind: ExprKind::Int(v),
        ty: Ty::Int(DEFAULT_INT),
    }
}

/// An untyped expression (a literal, or arithmetic of literals) given the integer type `t`
/// its context pins, as Rust's inference types every literal in it
fn retype(e: Expr, t: Int) -> R<Expr> {
    let ty = Ty::Int(t);
    Ok(match e.kind {
        ExprKind::Int(v) => int_lit(t, v)?,
        ExprKind::Unary(op, x) => Expr {
            kind: ExprKind::Unary(op, Box::new(retype(*x, t)?)),
            ty,
        },
        // a shift's amount keeps its own type
        ExprKind::Binary(op @ (BinOp::Shl | BinOp::Shr), l, r) => Expr {
            kind: ExprKind::Binary(op, Box::new(retype(*l, t)?), r),
            ty,
        },
        ExprKind::Binary(op, l, r) if !op.is_cmp() && !matches!(op, BinOp::And | BinOp::Or) => {
            Expr {
                kind: ExprKind::Binary(op, Box::new(retype(*l, t)?), Box::new(retype(*r, t)?)),
                ty,
            }
        }
        kind => cast(Expr { kind, ty: e.ty }, ty),
    })
}

/// The place an expression names, or an error when it names none
fn to_place(e: Expr) -> R<Place> {
    try_place(&e).ok_or_else(|| "assignment to a non-place".to_string())
}

/// Whether `e` is a snapshot reference `&expr` (or `&mut expr`) whose operand is not a pure
/// Rust place (e.g. `&{ x }` or `&{ x }[0]`), forcing a temporary copy rather than borrowing
/// the place.
fn is_snapshot_ref(e: &SynExpr) -> bool {
    match strip_parens(e) {
        SynExpr::Reference(r) => !is_rust_place(&r.expr),
        _ => false,
    }
}

/// Whether `e` is a mutable reference `&mut expr` to a temporary value (e.g. `&mut { x }`),
/// which mutates a copy in Rust rather than the original local.
fn is_mut_snapshot_ref(e: &SynExpr) -> bool {
    match strip_parens(e) {
        SynExpr::Reference(r) if r.mutability.is_some() => !is_rust_place(&r.expr),
        _ => false,
    }
}

/// Whether `e` is a pure Rust place expression (path, deref of a place or reference to a place,
/// index, or field over a place).
fn is_rust_place(e: &SynExpr) -> bool {
    match strip_parens(e) {
        SynExpr::Path(_) => true,
        SynExpr::Unary(u) if matches!(u.op, SynUn::Deref(_)) => is_rust_ref_to_place(&u.expr),
        SynExpr::Index(ix) => is_rust_place(&ix.expr),
        SynExpr::Field(f) => is_rust_place(&f.base),
        _ => false,
    }
}

/// Whether `e` evaluates to a reference pointing at a pure Rust place (either a place holding a
/// reference, or `&place` / `&mut place`, excluding temporaries such as `&mut { y }`).
fn is_rust_ref_to_place(e: &SynExpr) -> bool {
    match strip_parens(e) {
        SynExpr::Reference(r) => is_rust_place(&r.expr),
        other => is_rust_place(other),
    }
}

fn strip_parens(mut e: &SynExpr) -> &SynExpr {
    loop {
        match e {
            SynExpr::Paren(p) => e = &p.expr,
            SynExpr::Group(g) => e = &g.expr,
            _ => return e,
        }
    }
}

fn try_place(e: &Expr) -> Option<Place> {
    Some(match &e.kind {
        ExprKind::Local(l) => Place::Local(*l),
        ExprKind::Index(a, i) => Place::Index(Box::new(try_place(a)?), i.clone()),
        ExprKind::Field(b, j) => Place::Field(Box::new(try_place(b)?), *j),
        _ => return None,
    })
}

/// The integer value of a pattern bound
fn pat_lit(e: &SynExpr) -> R<i128> {
    match e {
        SynExpr::Lit(syn::ExprLit {
            lit: Lit::Int(li), ..
        }) => lit_value(li),
        SynExpr::Unary(syn::ExprUnary {
            op: SynUn::Neg(_),
            expr,
            ..
        }) => match &**expr {
            SynExpr::Lit(syn::ExprLit {
                lit: Lit::Int(li), ..
            }) => Ok(lit_value(li)?.wrapping_neg()),
            _ => Err("unsupported pattern bound".into()),
        },
        _ => Err("unsupported pattern bound".into()),
    }
}

/// The tests `x` (of type `it`) passes for each alternative of `p`
fn pat_tests(p: &Pat, it: Int, x: &Expr, out: &mut Vec<Expr>) -> R<()> {
    let lit = |e: &SynExpr| -> R<Expr> { int_lit(it, pat_lit(e)?) };
    let truth = || Expr {
        kind: ExprKind::Bool(true),
        ty: Ty::Bool,
    };
    match p {
        Pat::Wild(_) => out.push(truth()),
        Pat::Lit(l) => out.push(bin(
            BinOp::Eq,
            x.clone(),
            lit(&SynExpr::Lit(l.clone()))?,
            Ty::Bool,
        )),
        Pat::Range(r) => {
            let mut t = Vec::new();
            if let Some(lo) = r.start.as_deref() {
                t.push(bin(BinOp::Ge, x.clone(), lit(lo)?, Ty::Bool));
            }
            if let Some(hi) = r.end.as_deref() {
                let op = if matches!(r.limits, syn::RangeLimits::Closed(_)) {
                    BinOp::Le
                } else {
                    BinOp::Lt
                };
                t.push(bin(op, x.clone(), lit(hi)?, Ty::Bool));
            }
            out.push(
                t.into_iter()
                    .reduce(|a, b| bin(BinOp::And, a, b, Ty::Bool))
                    .unwrap_or_else(truth),
            );
        }
        Pat::Or(o) => {
            for c in &o.cases {
                pat_tests(c, it, x, out)?;
            }
        }
        _ => return Err("unsupported matches! pattern".into()),
    }
    Ok(())
}

/// Whether every arm of `mt` unconditionally diverges via `return` or `break 'enclosing` (so the
/// `match` can lower directly as a diverging `Stmt::Switch` with no synthetic `Stmt::Labeled`).
fn match_arms_all_diverge(mt: &ExprMatch, enclosing_label: Option<&str>) -> bool {
    !mt.arms.is_empty()
        && mt
            .arms
            .iter()
            .all(|a| expr_always_diverges(&a.body, enclosing_label))
}

fn expr_always_diverges(e: &SynExpr, enclosing_label: Option<&str>) -> bool {
    match strip_parens(e) {
        SynExpr::Return(_) => true,
        SynExpr::Continue(c) if c.label.is_none() => true,
        SynExpr::Loop(lp) => !syn_block_has_bare_break(&lp.body),
        SynExpr::Break(br) => {
            matches!(
                (&br.label, enclosing_label),
                (Some(l), Some(target)) if ident_str(&l.ident) == target
            )
        }
        SynExpr::Block(b) if b.label.is_none() => b.block.stmts.iter().any(|s| match s {
            SynStmt::Expr(inner, _) => expr_always_diverges(inner, enclosing_label),
            _ => false,
        }),
        SynExpr::If(i) => {
            i.else_branch
                .as_ref()
                .is_some_and(|(_, els)| expr_always_diverges(els, enclosing_label))
                && i.then_branch.stmts.iter().any(|s| match s {
                    SynStmt::Expr(inner, _) => expr_always_diverges(inner, enclosing_label),
                    _ => false,
                })
        }
        SynExpr::Match(m) => match_arms_all_diverge(m, enclosing_label),
        _ => false,
    }
}

fn syn_block_has_bare_break(b: &SynBlock) -> bool {
    b.stmts.iter().any(|s| match s {
        SynStmt::Expr(e, _) => syn_expr_has_bare_break(e),
        _ => false,
    })
}

fn syn_expr_has_bare_break(e: &SynExpr) -> bool {
    match strip_parens(e) {
        SynExpr::Break(br) => br.label.is_none(),
        SynExpr::Block(b) => syn_block_has_bare_break(&b.block),
        SynExpr::If(i) => {
            syn_block_has_bare_break(&i.then_branch)
                || i.else_branch
                    .as_ref()
                    .is_some_and(|(_, els)| syn_expr_has_bare_break(els))
        }
        SynExpr::Match(m) => m.arms.iter().any(|a| syn_expr_has_bare_break(&a.body)),
        // Nested loops consume their own bare `break`.
        SynExpr::Loop(_) | SynExpr::While(_) | SynExpr::ForLoop(_) => false,
        _ => false,
    }
}

fn arm_cases(p: &Pat, it: Int, out: &mut Vec<i128>, default: &mut bool) -> R<()> {
    match p {
        Pat::Wild(_) => *default = true,
        Pat::Lit(l) => {
            let Lit::Int(li) = &l.lit else {
                return Err("non-integer match pattern".into());
            };
            let v = lit_value(li)?;
            int_lit(it, v)?;
            out.push(v);
        }
        Pat::Or(o) => {
            for c in &o.cases {
                arm_cases(c, it, out, default)?;
            }
        }
        _ => return Err("unsupported match pattern".into()),
    }
    Ok(())
}

/// Whether `f` contains any inline `sink.pruned(...)` call.
fn func_has_sink_pruned(f: &Func) -> bool {
    fn in_block(b: &Block) -> bool {
        b.stmts.iter().any(in_stmt)
    }
    fn in_stmt(s: &Stmt) -> bool {
        match s {
            Stmt::Let { init: e, .. }
            | Stmt::Expr(e)
            | Stmt::Return(Some(e))
            | Stmt::Exit { value: Some(e), .. } => in_expr(e),
            Stmt::Assign { place, value } => in_place(place) || in_expr(value),
            Stmt::LetRef { place, .. } => in_place(place),
            Stmt::If { cond, then, els } => {
                in_expr(cond) || in_block(then) || els.as_ref().is_some_and(in_block)
            }
            Stmt::While { cond, body } => in_expr(cond) || in_block(body),
            Stmt::Loop { body } | Stmt::Labeled { body, .. } | Stmt::Block(body) => in_block(body),
            Stmt::Switch { scrutinee, arms } => {
                in_expr(scrutinee) || arms.iter().any(|a| in_block(&a.body))
            }
            Stmt::Break | Stmt::Continue | Stmt::Return(None) | Stmt::Exit { value: None, .. } => {
                false
            }
        }
    }
    fn in_place(p: &Place) -> bool {
        match p {
            Place::Local(_) => false,
            Place::Index(b, i) => in_place(b) || in_expr(i),
            Place::Field(b, _) => in_place(b),
        }
    }
    fn in_expr(e: &Expr) -> bool {
        match &e.kind {
            ExprKind::Sink(SinkCall::Pruned(_)) => true,
            ExprKind::Block { body, .. } => in_block(body),
            ExprKind::Unary(_, x)
            | ExprKind::Cast(x)
            | ExprKind::Field(x, _)
            | ExprKind::Fill(x)
            | ExprKind::Sink(SinkCall::Emit(x)) => in_expr(x),
            ExprKind::Binary(_, a, b) | ExprKind::Index(a, b) => in_expr(a) || in_expr(b),
            ExprKind::Select(c, a, b) => in_expr(c) || in_expr(a) || in_expr(b),
            ExprKind::Intrinsic(_, xs)
            | ExprKind::Array(xs)
            | ExprKind::Tuple(xs)
            | ExprKind::Host(_, xs)
            | ExprKind::Arena(_, xs) => xs.iter().any(in_expr),
            ExprKind::Call { args, .. } => args.iter().any(|a| match a {
                Arg::Value(x) => in_expr(x),
                Arg::Place(p) => in_place(p),
            }),
            _ => false,
        }
    }
    in_block(&f.body)
}

fn is_shift(op: &SynBin) -> bool {
    matches!(op, SynBin::Shl(_) | SynBin::Shr(_))
}

fn is_compound(op: &SynBin) -> bool {
    matches!(
        op,
        SynBin::AddAssign(_)
            | SynBin::SubAssign(_)
            | SynBin::MulAssign(_)
            | SynBin::DivAssign(_)
            | SynBin::RemAssign(_)
            | SynBin::BitAndAssign(_)
            | SynBin::BitOrAssign(_)
            | SynBin::BitXorAssign(_)
            | SynBin::ShlAssign(_)
            | SynBin::ShrAssign(_)
    )
}

/// The plain operator a compound assignment applies
fn compound_base(op: &SynBin) -> SynBin {
    match op {
        SynBin::AddAssign(_) => SynBin::Add(Default::default()),
        SynBin::SubAssign(_) => SynBin::Sub(Default::default()),
        SynBin::MulAssign(_) => SynBin::Mul(Default::default()),
        SynBin::DivAssign(_) => SynBin::Div(Default::default()),
        SynBin::RemAssign(_) => SynBin::Rem(Default::default()),
        SynBin::BitAndAssign(_) => SynBin::BitAnd(Default::default()),
        SynBin::BitOrAssign(_) => SynBin::BitOr(Default::default()),
        SynBin::BitXorAssign(_) => SynBin::BitXor(Default::default()),
        SynBin::ShlAssign(_) => SynBin::Shl(Default::default()),
        _ => SynBin::Shr(Default::default()),
    }
}

/// Whether `e`'s type comes only from its context: an unsuffixed literal, or arithmetic of them
fn is_untyped(e: &SynExpr) -> bool {
    match e {
        SynExpr::Lit(l) => matches!(&l.lit, Lit::Int(i) if i.suffix().is_empty()),
        SynExpr::Paren(p) => is_untyped(&p.expr),
        SynExpr::Group(g) => is_untyped(&g.expr),
        SynExpr::Unary(u) => !matches!(u.op, SynUn::Deref(_)) && is_untyped(&u.expr),
        SynExpr::Binary(b) => {
            !is_shift(&b.op) && is_untyped(&b.left) && is_untyped(&b.right)
                || is_shift(&b.op) && is_untyped(&b.left)
        }
        _ => false,
    }
}

/// Whether `e` is an unsuffixed integer literal, parenthesized, negated or inverted, which
/// rustc types from a cast's target where it would type an expression of literals `i32`
fn is_lone_lit(e: &SynExpr) -> bool {
    match e {
        SynExpr::Lit(l) => matches!(&l.lit, Lit::Int(i) if i.suffix().is_empty()),
        SynExpr::Paren(p) => is_lone_lit(&p.expr),
        SynExpr::Group(g) => is_lone_lit(&g.expr),
        SynExpr::Unary(u) => matches!(u.op, SynUn::Neg(_) | SynUn::Not(_)) && is_lone_lit(&u.expr),
        _ => false,
    }
}

fn sole_expr(b: &SynBlock) -> Option<&SynExpr> {
    match b.stmts.as_slice() {
        [SynStmt::Expr(e, None)]
            if !matches!(
                e,
                SynExpr::Block(_)
                    | SynExpr::If(_)
                    | SynExpr::Match(_)
                    | SynExpr::While(_)
                    | SynExpr::Loop(_)
            ) || matches!(e, SynExpr::If(i) if i.else_branch.is_some() && sole_expr(&i.then_branch).is_some() && i.else_branch.as_ref().is_some_and(|(_, x)| sole_else(x).is_some())) =>
        {
            Some(e)
        }
        _ => None,
    }
}

fn sole_else(e: &SynExpr) -> Option<&SynExpr> {
    match e {
        SynExpr::Block(b) if b.label.is_none() => sole_expr(&b.block),
        SynExpr::If(i)
            if i.else_branch.is_some()
                && sole_expr(&i.then_branch).is_some()
                && i.else_branch
                    .as_ref()
                    .is_some_and(|(_, x)| sole_else(x).is_some()) =>
        {
            Some(e)
        }
        _ => None,
    }
}

fn expr_kind(e: &SynExpr) -> &'static str {
    match e {
        SynExpr::Closure(_) => "closure",
        SynExpr::Macro(_) => "macro",
        SynExpr::ForLoop(_) => "for loop",
        SynExpr::Struct(_) => "struct literal",
        SynExpr::Range(_) => "range",
        SynExpr::Let(_) => "let condition",
        SynExpr::Try(_) => "?",
        SynExpr::Unsafe(_) => "unsafe block",
        _ => "of this kind",
    }
}
