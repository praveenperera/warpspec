//! Assign constant handles with the same arena and replay order as both CPU runners

use std::collections::HashMap;

use warpspec_intern::compiled::{CompiledArena, Seed as CompiledSeed};
use warpspec_intern::{
    InternArena, NameOrder, Rt, Unanswered,
    gm::{self, SeedOp, encode_seed, seed_op},
};
use warpspec_lir::build::{BlockBuilder, BuildResult, ModuleBuilder, StagedVal};
use warpspec_lir::interp::{Error as InterpError, Sink, Value};
use warpspec_lir::ir::{ArenaFn, Int, Intern, LazySet};
use warpspec_value::canon::{CanonValue, Node, Read, Reader};

pub(super) struct Seed {
    arena: InternArena,
    order: Vec<String>,
    ops: Vec<(SeedOp, u32)>,
    ids: HashMap<SeedOp, u32>,
    lazies: Vec<LazySet>,
    enums: Vec<Vec<u32>>,
}

impl Seed {
    pub(super) fn new(order: &[String]) -> Self {
        Self {
            arena: InternArena::new().with_order(NameOrder::new(order.iter().map(String::as_str))),
            order: order.to_vec(),
            ops: Vec::new(),
            ids: HashMap::new(),
            lazies: Vec::new(),
            enums: Vec::new(),
        }
    }

    fn push(&mut self, op: SeedOp) -> Rt<u32> {
        if let Some(id) = self.ids.get(&op) {
            return Ok(*id);
        }
        let id = seed_op(&self.arena, &op)?;
        self.ids.insert(op.clone(), id);
        self.ops.push((op, id));
        Ok(id)
    }

    pub(super) fn value(&mut self, value: &CanonValue) -> Rt<u32> {
        let op = match value.node() {
            Node::Bool(b) => SeedOp::Bool(b),
            Node::Int(i) => SeedOp::Int(i),
            Node::Str(s) => SeedOp::Str(Reader.str_text(s).into()),
            Node::Model(m) => SeedOp::Model(Reader.model_name(m).into()),
            Node::Seq(xs) => SeedOp::Seq(xs.iter().map(|x| self.value(x)).collect::<Rt<_>>()?),
            Node::Set(xs) => SeedOp::Set(xs.iter().map(|x| self.value(x)).collect::<Rt<_>>()?),
            Node::Unsorted(xs) => {
                SeedOp::Unsorted(xs.iter().map(|x| self.value(x)).collect::<Rt<_>>()?)
            }
            Node::Unlisted(part) => SeedOp::Unsorted(vec![self.value(part)?]),
            Node::Rec(fs) => SeedOp::Rec(
                fs.iter()
                    .map(|(n, x)| {
                        Ok((self.push(SeedOp::Field(n.as_str().into()))?, self.value(x)?))
                    })
                    .collect::<Rt<_>>()?,
            ),
            Node::Fun(kvs) => SeedOp::Func(
                kvs.iter()
                    .map(|(k, x)| Ok((self.value(k)?, self.value(x)?)))
                    .collect::<Rt<_>>()?,
            ),
        };
        self.push(op)
    }

    /// Seed the closed domain of a small mask, in bit order. Check that TLC can
    /// normalize the universe before seeding any subset of it.
    pub(super) fn small_sets(
        &mut self,
        tree: &warpspec_value::canon::Tree,
        elems: &[CanonValue],
    ) -> Rt<Option<Vec<u32>>> {
        if elems.len() > 3 || tree.set(elems.to_vec()).is_err() {
            return Ok(None);
        }
        let elems = elems
            .iter()
            .map(|v| self.value(v))
            .collect::<Rt<Vec<_>>>()?;
        let handles = (0..1 << elems.len())
            .map(|mask| {
                let members = elems
                    .iter()
                    .enumerate()
                    .filter_map(|(i, &h)| (mask & (1 << i) != 0).then_some(h))
                    .collect();
                self.push(SeedOp::Set(members))
            })
            .collect::<Rt<_>>()?;
        Ok(Some(handles))
    }

    /// The id the arena knows the record field `name` by
    pub(super) fn field(&mut self, name: &str) -> Rt<u32> {
        self.push(SeedOp::Field(name.into()))
    }

    /// Gives each checked state enumeration one shared handle table
    pub(super) fn enum_table(&mut self, handles: Vec<u32>) -> String {
        let id = self
            .enums
            .iter()
            .position(|xs| *xs == handles)
            .unwrap_or_else(|| {
                self.enums.push(handles);
                self.enums.len() - 1
            });
        format!("enum_handles_{id}")
    }

    pub(super) fn declare_enums(&self, out: &mut ModuleBuilder) -> BuildResult<()> {
        for (i, handles) in self.enums.iter().enumerate() {
            out.add_u32_table(format!("enum_handles_{i}"), handles)?;
        }
        Ok(())
    }

    pub(super) fn lazy_index(&mut self, set: LazySet) -> BuildResult<u32> {
        if let Some(i) = self.lazies.iter().position(|s| *s == set) {
            return super::rep::index(i);
        }
        let i = super::rep::index(self.lazies.len())?;
        self.lazies.push(set);
        Ok(i)
    }

    pub(super) fn descriptor(&self) -> Intern {
        let (seed, seed_strs) = encode_seed(&self.ops);
        Intern {
            order: self.order.clone(),
            seed,
            seed_strs,
            lazies: self.lazies.clone(),
            ..Intern::default()
        }
    }
}

/// Consume an abandoned scratch buffer without trying to intern its partial value.
pub(super) fn discard_buffer(b: &mut BlockBuilder<'_, '_>, token: StagedVal) -> BuildResult<()> {
    b.arena_stmt(
        ArenaFn::VecPush,
        vec![token.clone(), StagedVal::u32(gm::FAILED)],
    )?;
    b.arena_stmt(ArenaFn::SeqOfVec, vec![token])
}

/// LIR interpreter sink backed by a seeded [`CompiledArena`], used by compile-time initial
/// checks (`initial_pruned` and `initial_views`) when lowered IR calls arena operations
pub(super) struct ArenaSink {
    arena: CompiledArena,
}

impl ArenaSink {
    pub(super) fn new(spec: &Intern) -> Self {
        let arena = CompiledArena::new(CompiledSeed {
            order: spec.order.clone(),
            steps: spec.seed.clone(),
            strs: spec.seed_strs.clone(),
            lazies: spec.lazies.iter().map(lazy).collect(),
            perms: spec.perms.clone(),
        });
        Self { arena }
    }

    pub(super) fn unanswered(&self) -> Option<&Unanswered> {
        self.arena.unanswered()
    }
}

fn lazy(l: &LazySet) -> gm::Lazy {
    let b = |l: &LazySet| Box::new(lazy(l));
    match l {
        LazySet::Fin(h) => gm::Lazy::Fin(*h),
        LazySet::Int => gm::Lazy::Int,
        LazySet::Any => gm::Lazy::Any,
        LazySet::Nat => gm::Lazy::Nat,
        LazySet::Str => gm::Lazy::Str,
        LazySet::Subset(s) => gm::Lazy::Subset(b(s)),
        LazySet::Seq(s) => gm::Lazy::Seq(b(s)),
        LazySet::FuncSet(d, r) => gm::Lazy::FuncSet(b(d), b(r)),
        LazySet::RecSet(fs) => gm::Lazy::RecSet(fs.iter().map(|(n, s)| (*n, lazy(s))).collect()),
        LazySet::Product(ss) => gm::Lazy::Product(ss.iter().map(lazy).collect()),
        LazySet::Cup(x, y) => gm::Lazy::Cup(b(x), b(y)),
    }
}

impl Sink for ArenaSink {
    fn generated(&mut self) {}
    fn overflow(&mut self) {}
    fn emit(&mut self, _: Value) {}
    fn pruned(&mut self, _: u32) {}

    fn arena(&mut self, f: ArenaFn, args: &[Value]) -> Result<Value, InterpError> {
        let bad = || InterpError::Malformed(format!("gm::{}: wrong arguments", f.name()));
        let u32_arg = |k: usize| match args.get(k) {
            Some(Value::Int(Int::U32, v)) => u32::try_from(*v).map_err(|_| bad()),
            _ => Err(bad()),
        };
        let u64_arg = |k: usize| match args.get(k) {
            Some(Value::Int(Int::U64, v)) => Ok(*v as u64),
            _ => Err(bad()),
        };
        let i64_arg = |k: usize| match args.get(k) {
            Some(Value::Int(Int::I64, v)) => Ok(*v as i64),
            _ => Err(bad()),
        };
        let bool_arg = |k: usize| match args.get(k) {
            Some(Value::Bool(b)) => Ok(*b),
            _ => Err(bad()),
        };
        let pair_u32 = |(v, ok): (u32, bool)| {
            Value::Tuple(vec![Value::int(Int::U32, i128::from(v)), Value::Bool(ok)])
        };
        let pair_bool = |(v, ok): (bool, bool)| Value::Tuple(vec![Value::Bool(v), Value::Bool(ok)]);
        let pair_i64 = |(v, ok): (i64, bool)| {
            Value::Tuple(vec![Value::int(Int::I64, i128::from(v)), Value::Bool(ok)])
        };
        let pair_slice = |((h, n), ok): ((u32, u64), bool)| {
            Value::Tuple(vec![
                Value::Tuple(vec![
                    Value::int(Int::U32, i128::from(h)),
                    Value::int(Int::U64, i128::from(n)),
                ]),
                Value::Bool(ok),
            ])
        };
        let a = &self.arena;
        Ok(match f {
            ArenaFn::Boolean => Value::int(Int::U32, i128::from(a.boolean(bool_arg(0)?))),
            ArenaFn::Int => pair_u32(a.int(i64_arg(0)?)),
            ArenaFn::Interval => pair_u32(a.interval(i64_arg(0)?, i64_arg(1)?)),
            ArenaFn::GetInt => pair_i64(a.get_int(u32_arg(0)?)),
            ArenaFn::GetBool => pair_bool(a.get_bool(u32_arg(0)?)),
            ArenaFn::IsABag => pair_bool(a.is_a_bag(u32_arg(0)?)),
            ArenaFn::Eq => pair_bool(a.eq(u32_arg(0)?, u32_arg(1)?, u32_arg(2)?)),
            ArenaFn::Mem => pair_bool(a.mem(u32_arg(0)?, u32_arg(1)?, u32_arg(2)?)),
            ArenaFn::Union => pair_u32(a.union(u32_arg(0)?, u32_arg(1)?, u32_arg(2)?)),
            ArenaFn::Inter => pair_u32(a.inter(u32_arg(0)?, u32_arg(1)?, u32_arg(2)?)),
            ArenaFn::Diff => pair_u32(a.diff(u32_arg(0)?, u32_arg(1)?, u32_arg(2)?)),
            ArenaFn::Subseteq => pair_bool(a.subseteq(u32_arg(0)?, u32_arg(1)?, u32_arg(2)?)),
            ArenaFn::IsInjective => pair_bool(a.is_injective(u32_arg(0)?, u32_arg(1)?)),
            ArenaFn::Card => pair_i64(a.card(u32_arg(0)?)),
            ArenaFn::BigUnion => pair_u32(a.big_union(u32_arg(0)?, u32_arg(1)?)),
            ArenaFn::Powerset => pair_u32(a.powerset(u32_arg(0)?)),
            ArenaFn::Unlisted => pair_u32(a.unlisted(u32_arg(0)?)),
            ArenaFn::Len => pair_i64(a.len(u32_arg(0)?)),
            ArenaFn::Head => pair_u32(a.head(u32_arg(0)?)),
            ArenaFn::Tail => pair_u32(a.tail(u32_arg(0)?)),
            ArenaFn::Append => pair_u32(a.append(u32_arg(0)?, u32_arg(1)?)),
            ArenaFn::Concat => pair_u32(a.concat(u32_arg(0)?, u32_arg(1)?)),
            ArenaFn::Subseq => pair_u32(a.subseq(u32_arg(0)?, i64_arg(1)?, i64_arg(2)?)),
            ArenaFn::IsTuple => Value::Bool(a.is_tuple(u32_arg(0)?, u64_arg(1)?)),
            ArenaFn::Apply => pair_u32(a.apply(u32_arg(0)?, u32_arg(1)?, u32_arg(2)?)),
            ArenaFn::Field => pair_u32(a.field(u32_arg(0)?, u32_arg(1)?)),
            ArenaFn::Except => {
                pair_u32(a.except(u32_arg(0)?, u32_arg(1)?, u32_arg(2)?, u32_arg(3)?))
            }
            ArenaFn::Range => pair_u32(a.range(u32_arg(0)?, u32_arg(1)?)),
            ArenaFn::Domain => pair_u32(a.domain(u32_arg(0)?)),
            ArenaFn::FuncMerge => pair_u32(a.func_merge(u32_arg(0)?, u32_arg(1)?, u32_arg(2)?)),
            ArenaFn::Single => pair_u32(a.single(u32_arg(0)?, u32_arg(1)?)),
            ArenaFn::MemLazy => pair_bool(a.mem_lazy(u32_arg(0)?, u32_arg(1)?)),
            ArenaFn::SubseteqLazy => pair_bool(a.subseteq_lazy(u32_arg(0)?, u32_arg(1)?)),
            ArenaFn::Permute => {
                Value::int(Int::U32, i128::from(a.permute(u32_arg(0)?, u32_arg(1)?)))
            }
            ArenaFn::OrbitOk => pair_bool(a.orbit_ok(u32_arg(0)?)),
            ArenaFn::SymLess => Value::Bool(a.sym_less(u32_arg(0)?, u32_arg(1)?)),
            ArenaFn::Members => pair_slice(a.members(u32_arg(0)?)),
            ArenaFn::Elems => pair_slice(a.elems(u32_arg(0)?)),
            ArenaFn::At => Value::int(Int::U32, i128::from(a.at(u32_arg(0)?, u64_arg(1)?))),
            ArenaFn::VecNew => Value::int(Int::U64, i128::from(a.vec_new())),
            ArenaFn::VecPush => {
                a.vec_push(u64_arg(0)?, u32_arg(1)?);
                Value::Unit
            }
            ArenaFn::VecPush2 => {
                a.vec_push2(u64_arg(0)?, u32_arg(1)?, u32_arg(2)?);
                Value::Unit
            }
            ArenaFn::SetOfVec => pair_u32(a.set_of_vec(u64_arg(0)?, u32_arg(1)?)),
            ArenaFn::SeqOfVec => pair_u32(a.seq_of_vec(u64_arg(0)?)),
            ArenaFn::RecOfVec => pair_u32(a.rec_of_vec(u64_arg(0)?)),
            ArenaFn::FunOfVec => pair_u32(a.fun_of_vec(u64_arg(0)?, u32_arg(1)?)),
        })
    }
}
