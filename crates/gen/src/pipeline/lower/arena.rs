//! Assign constant handles with the same arena and replay order as both CPU runners

use std::collections::HashMap;

use warpspec_intern::{
    InternArena, NameOrder, Rt,
    gm::{SeedOp, encode_seed, seed_op},
};
use warpspec_lir::ir::Intern;
use warpspec_value::canon::{CanonValue, Node, Read, Reader};

pub(super) struct Seed {
    arena: InternArena,
    order: Vec<String>,
    ops: Vec<(SeedOp, u32)>,
    ids: HashMap<SeedOp, u32>,
}

impl Seed {
    pub(super) fn new(order: &[String]) -> Self {
        Self {
            arena: InternArena::new().with_order(NameOrder::new(order.iter().map(String::as_str))),
            order: order.to_vec(),
            ops: Vec::new(),
            ids: HashMap::new(),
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

    /// The id the arena knows the record field `name` by
    pub(super) fn field(&mut self, name: &str) -> Rt<u32> {
        self.push(SeedOp::Field(name.into()))
    }

    pub(super) fn descriptor(&self) -> Intern {
        let (seed, seed_strs) = encode_seed(&self.ops);
        Intern {
            order: self.order.clone(),
            seed,
            seed_strs,
            ..Intern::default()
        }
    }
}
