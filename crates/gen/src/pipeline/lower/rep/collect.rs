//! The walk that lists every value a run can meet at each sort, before any form is chosen

use std::collections::{BTreeSet, HashMap, HashSet};

use warpspec_value::canon::{CanonValue, Node, Tree};

use super::super::compare::Compared;
use super::super::mask::{Universe, UniverseId};
use super::bounds::ValInfo;
use super::capacity::{Rooms, Transfer};
use super::flow::{collect_bounds, visit_program};
use super::{
    CompoundKeys, Compounds, Kind, MAX_UNIVERSE, Rep, Universes, canonical, check_universe, index,
    unsupported,
};
use crate::pipeline::analysis::MAX_SET_BITS;
use crate::pipeline::core_ir::visit::{Seen, Use};
use crate::pipeline::core_ir::{
    Collect, CoreBinOp, CoreExpr, CoreProgram, CoreUnOp, CoreVal, Domain, SetSource, Sort, TempId,
};
use crate::pipeline::specialize::{Registers, sorts};
use crate::pipeline::symmetry::Group;
use crate::pipeline::types::{DeclineReason, LayoutPlan, VarRepr};

impl Universes {
    /// The scalars a represented set or function can hold: every string, model value and
    /// part of a compound constant in `model`, every integer in a key position (a set member,
    /// a membership test, a function key), and a layout's finite domains; with the positions
    /// `1..cap` of a sequence whose domain the model takes
    pub fn collect(
        program: &CoreProgram,
        layout: &LayoutPlan,
        tree: &Tree,
        names: &[String],
        compound: CompoundKeys,
        symmetry: Option<&Group>,
        registers: &Registers,
    ) -> Result<Self, DeclineReason> {
        let mut seen: Vec<CanonValue> = Vec::new();
        // a permutation may move a value the layout holds to one the model never names
        seen.extend(symmetry.into_iter().flat_map(Group::atoms).cloned());
        let mut fields = std::collections::BTreeSet::new();
        let mut rooms = Rooms::default();
        let mut set_members = Vec::new();
        let mut fun_keys = Vec::new();
        for var in layout
            .schema
            .vars
            .iter()
            .chain(layout.view.iter().flat_map(|v| &v.vars))
        {
            // a value a layout lists (an enumeration's members, a bitset's universe, a
            // function's keys) may hold sequences and sets the runtime must also represent
            repr_values(&var.repr, &mut |v| {
                scalars(v, &mut seen, &mut fields);
                rooms.constant(v);
                function_keys(v, &mut fun_keys);
            });
            repr_keys(&var.repr, &mut fun_keys);
            rooms.layout(&var.sort, &var.repr);
            stored_parts(&var.sort, &var.repr, &mut |sort, part| {
                if let Stored::Value(v) = part {
                    held_parts(sort, v, &mut |sort, v| {
                        if let (Sort::Set(elem), Node::Set(xs)) = (sort, v.node()) {
                            set_members.extend(xs.iter().map(|x| ((**elem).clone(), x.clone())));
                        }
                    });
                }
            });
        }
        let mut domain_seq_sorts: Vec<Sort> = Vec::new();
        let mut computes_whole = false;
        let mut static_sorts = Vec::new();
        let mut constant_functions = Vec::new();
        let mut constants = Vec::new();
        visit_program(program, &mut |seen_now| match seen_now {
            Seen::Val(v, keyish) => {
                if let CoreVal::Static(c) = v {
                    let sort = sorts::of_value(c);
                    if !variant_names(&sort).is_empty() {
                        static_sorts.push(sort.clone());
                    }
                    constant_functions.push(sort);
                    constants.push(c.clone());
                    rooms.constant(c);
                    function_keys(c, &mut fun_keys);
                    // a bare integer elsewhere (a bound, an addend) is no member of any set
                    if keyish == Use::Key || !matches!(c.node(), Node::Int(_)) {
                        scalars(c, &mut seen, &mut fields);
                    }
                }
            }
            Seen::Key(c) => {
                rooms.constant(c);
                scalars(c, &mut seen, &mut fields);
                function_keys(c, &mut fun_keys);
                fun_keys.push(c.clone());
            }
            Seen::Producer(sort, n) => rooms.reserve_set(sort, n),
            Seen::Coerce(v, target) => rooms.coerce(v, target),
            Seen::Let(_, sort, expr) => match expr {
                CoreExpr::Val(v) | CoreExpr::Convert { value: v, .. } => rooms.coerce(v, sort),
                CoreExpr::Select {
                    then_val, else_val, ..
                } => {
                    rooms.coerce(then_val, sort);
                    rooms.coerce(else_val, sort);
                }
                CoreExpr::First(v) => {
                    rooms.reserve_set(&sorts::of(v), 1);
                    let elem = sorts::elem(&sorts::of(v));
                    rooms.flow(&elem, sort);
                }
                CoreExpr::Set(s) => match &s.source {
                    SetSource::Power(v) => {
                        rooms.reserve_set(&sorts::of(v), 1);
                        if let Sort::Set(elem) = sort {
                            rooms.transfer(&sorts::of(v), elem, Transfer::Sequences);
                        }
                    }
                    SetSource::Flatten(v) => {
                        let elem = sorts::elem(&sorts::of(v));
                        rooms.reserve_set(&elem, 1);
                        rooms.flow(&elem, sort);
                    }
                    SetSource::Combine(_, x, y) => {
                        rooms.flow(&sorts::of(x), sort);
                        rooms.flow(&sorts::of(y), sort);
                    }
                    SetSource::Listed(xs) => {
                        if let Sort::Set(elem) = sort {
                            for x in xs {
                                rooms.flow(&sorts::of(x), elem);
                            }
                        }
                    }
                    SetSource::Image { graph, .. } => {
                        if let Sort::Set(elem) = sort {
                            for (_, y) in graph {
                                rooms.flow(&sorts::of_value(y), elem);
                                rooms.constant_as(elem, y, Transfer::Sequences);
                            }
                        }
                    }
                    SetSource::Comprehension { kind, plan, .. } => {
                        if let Sort::Set(elem) = sort
                            && *kind == Collect::Filter
                            && let [b] = plan.bounds.as_slice()
                            && let Domain::Set(s) = &b.domain
                        {
                            rooms.flow(&sorts::elem(&sorts::of(s)), elem);
                        }
                    }
                },
                CoreExpr::MakeSeq(vs) => {
                    if let Sort::Tuple(ts) = sort {
                        vs.iter().zip(ts).for_each(|(v, t)| {
                            rooms.flow(&sorts::of(v), t);
                        });
                    } else if let Sort::Seq(elem) = sort {
                        rooms.reserve_seq(sort, u32::try_from(vs.len()).unwrap_or(u32::MAX));
                        vs.iter().for_each(|v| {
                            rooms.flow(&sorts::of(v), elem);
                        });
                    }
                }
                CoreExpr::MakeRecord(fs) => {
                    if let Sort::Record(gs) = sort {
                        for (n, v) in fs {
                            if let Some(t) = gs.get(n) {
                                rooms.flow(&sorts::of(v), t);
                            }
                        }
                    }
                }
                CoreExpr::Except { base, key, value } => {
                    rooms.flow(&sorts::of(base), sort);
                    if let Sort::Function { range, .. } | Sort::Seq(range) = sort {
                        rooms.flow(&sorts::of(value), range);
                    } else if let Sort::Record(gs) = sort
                        && let CoreVal::Static(k) = key
                        && let Node::Str(n) = k.node()
                        && let Some(t) = gs.get(n.as_str())
                    {
                        rooms.flow(&sorts::of(value), t);
                    }
                }
                CoreExpr::Insert { base, value, .. } => {
                    rooms.flow(&sorts::of(base), sort);
                    if let Sort::Function { range, .. } = sort {
                        rooms.flow(&sorts::of(value), range);
                    }
                }
                CoreExpr::Binary(CoreBinOp::Append, x, y) => {
                    rooms.flow(&sorts::of(x), sort);
                    if let Sort::Seq(elem) = sort {
                        rooms.flow(&sorts::of(y), elem);
                    }
                }
                CoreExpr::Binary(CoreBinOp::Concat, x, y) => {
                    rooms.flow(&sorts::of(x), sort);
                    rooms.flow(&sorts::of(y), sort);
                }
                CoreExpr::Binary(CoreBinOp::Apply, f, k) => match sorts::of(f) {
                    Sort::Seq(elem) | Sort::Function { range: elem, .. } => {
                        rooms.transfer(&elem, sort, Transfer::Sequences);
                    }
                    Sort::Tuple(xs) => {
                        xs.iter()
                            .for_each(|x| rooms.transfer(x, sort, Transfer::Sequences));
                    }
                    Sort::Record(fs) => {
                        if let CoreVal::Static(c) = k
                            && let Node::Str(n) = c.node()
                            && let Some(t) = fs.get(n.as_str())
                        {
                            rooms.transfer(t, sort, Transfer::Sequences);
                        } else {
                            fs.values()
                                .for_each(|t| rooms.transfer(t, sort, Transfer::Sequences));
                        }
                    }
                    Sort::Variants(rows) => {
                        for fs in &rows {
                            if let CoreVal::Static(c) = k
                                && let Node::Str(n) = c.node()
                            {
                                if let Some(t) = fs.get(n.as_str()) {
                                    rooms.transfer(t, sort, Transfer::Sequences);
                                }
                            } else {
                                fs.values()
                                    .for_each(|t| rooms.transfer(t, sort, Transfer::Sequences));
                            }
                        }
                    }
                    Sort::Bottom
                    | Sort::Bool
                    | Sort::Int
                    | Sort::Str
                    | Sort::Symbol
                    | Sort::Model
                    | Sort::Set(_)
                    | Sort::Dynamic => {}
                },
                CoreExpr::Unary(CoreUnOp::Head, v) => {
                    let elem = sorts::apply(&sorts::of(v));
                    rooms.flow(&elem, sort);
                }
                CoreExpr::Unary(CoreUnOp::Tail, v) => {
                    rooms.flow_tail(&sorts::of(v), sort);
                    if let CoreVal::Static(c) = v
                        && let Node::Seq(xs) = c.node()
                        && !xs.is_empty()
                    {
                        rooms.reserve_seq(sort, u32::try_from(xs.len() - 1).unwrap_or(u32::MAX));
                        for x in &xs[1..] {
                            rooms.widen_elem_const(sort, x);
                        }
                    }
                }
                CoreExpr::Unary(CoreUnOp::Domain, v) => {
                    let s = sorts::of(v);
                    if matches!(s, Sort::Seq(_)) && !domain_seq_sorts.contains(&s) {
                        domain_seq_sorts.push(s);
                    }
                }
                CoreExpr::ReadVar(_)
                | CoreExpr::ReadPrime(_)
                | CoreExpr::Unary(..)
                | CoreExpr::Binary(..) => {}
                CoreExpr::Arena { .. } => computes_whole = true,
            },
            Seen::State(..) => {}
        });
        // DOMAIN lists every key a function of its sort may have in the form of that sort
        for sort in &program.temps {
            if let Sort::Function { dom, .. } = sort {
                for key in &fun_keys {
                    if sorts::join(dom, &sorts::of_value(key)) == **dom {
                        rooms.constant_as(dom, key, Transfer::Both);
                    }
                }
            }
        }
        let bounds = collect_bounds(program, layout, &mut rooms, registers.joined);
        rooms.propagate_sequences();
        let domain_seq_cap = domain_seq_sorts
            .iter()
            .map(|s| rooms.seq_cap(s))
            .max()
            .unwrap_or(0);
        if !domain_seq_sorts.is_empty() {
            check_universe(domain_seq_cap as usize)?;
            seen.extend(
                (1..=domain_seq_cap).map(|i| tree.int(i32::try_from(i).unwrap_or(i32::MAX))),
            );
        }
        for name in program
            .temps
            .iter()
            .chain(
                layout
                    .schema
                    .vars
                    .iter()
                    .chain(layout.view.iter().flat_map(|v| &v.vars))
                    .map(|v| &v.sort),
            )
            .chain(&static_sorts)
            .flat_map(variant_names)
        {
            if let Some(n) = tree.names().get(name) {
                seen.push(
                    tree.str(n)
                        .map_err(|_| unsupported("unranked record key".into()))?,
                );
            }
        }
        let needs_arena = layout
            .schema
            .vars
            .iter()
            .any(|v| sorts::has_dynamic(&v.sort))
            || layout.schema.uses_intern
            || layout.view.as_ref().is_some_and(|v| v.uses_intern)
            || computes_whole
            || program.temps.iter().any(sorts::has_dynamic);
        // resolved records can be compared as functions, whose keys use startup order
        if needs_arena {
            for key in fields {
                if let Some(n) = tree.names().get(&key) {
                    seen.push(
                        tree.str(n)
                            .map_err(|_| unsupported("unranked record key".into()))?,
                    );
                }
            }
        }
        let mut u = Universes {
            compared: Compared::default(),
            seed: needs_arena
                .then(|| std::cell::RefCell::new(super::super::arena::Seed::new(names))),
            bools: vec![tree.bool(false), tree.bool(true)],
            ints: Vec::new(),
            int_keys: canonical(
                fun_keys
                    .iter()
                    .filter(|v| Kind::of_value(v) == Some(Kind::Int))
                    .cloned()
                    .collect(),
                tree,
            )?,
            strs: Vec::new(),
            models: Vec::new(),
            symbols: Vec::new(),
            compounds: Vec::new(),
            listed: Vec::new(),
            rooms,
            packed_seqs: Vec::new(),
            seq_packs: HashMap::new(),
            domain_seq_cap,
        };
        // each kind sorts apart, where TLC's order is total
        for k in [Kind::Int, Kind::Str, Kind::Model] {
            let xs = seen
                .iter()
                .filter(|v| Kind::of_value(v) == Some(k))
                .cloned()
                .collect();
            *u.values_mut(k) = canonical(xs, tree)?;
        }
        if layout
            .schema
            .vars
            .iter()
            .any(|v| sorts::contains(&v.sort, &Sort::Symbol))
        {
            // the register conversion keeps model ranks and offsets string ranks
            let symbols: Vec<_> = u.models.iter().chain(&u.strs).cloned().collect();
            if canonical(symbols.clone(), tree)? != symbols {
                return Err(unsupported("mixed symbols without a common order".into()));
            }
            index(symbols.len()).map_err(|_| unsupported("too many scalar symbols".into()))?;
            u.symbols = symbols;
        }
        let mut domains = Vec::new();
        for sort in program
            .temps
            .iter()
            .chain(
                layout
                    .schema
                    .vars
                    .iter()
                    .chain(layout.view.iter().flat_map(|v| &v.vars))
                    .map(|v| &v.sort),
            )
            .chain(&constant_functions)
        {
            compound_domains(sort, &mut domains);
        }
        match compound {
            CompoundKeys::Indexed => {}
            CompoundKeys::Refused => domains.clear(),
        }
        for sort in domains {
            if sorts::has_dynamic(&sort) {
                return Err(DeclineReason::IdentitySensitive {
                    op: None,
                    expr: None,
                    why: "a function on compound keys TLC may compare by receiver".into(),
                });
            }
            let keys = fun_keys
                .iter()
                .filter(|v| sorts::join(&sort, &sorts::of_value(v)) == sort)
                .cloned()
                .collect();
            let keys = canonical(keys, tree)?;
            u.compounds.push(Compounds { sort, keys });
        }
        // DOMAIN of a function or a variant record yields its whole domain, which a temporary of
        // the domain's set sort must hold even where a smaller listed set placed that sort
        for sort in &program.temps {
            match sort {
                Sort::Function { dom, .. } => {
                    if let Some(k) = u.keys_of(dom)
                        && u.keys(k).len() <= MAX_UNIVERSE
                    {
                        let n = u.keys(k).len() as u32;
                        u.rooms.reserve_set(&Sort::Set(dom.clone()), n);
                    }
                }
                Sort::Variants(rows) => {
                    let widest = rows.iter().map(|fields| fields.len()).max().unwrap_or(0);
                    let n = u32::try_from(widest).unwrap_or(u32::MAX);
                    u.rooms.reserve_set(&Sort::Set(Box::new(Sort::Str)), n);
                }
                Sort::Bottom
                | Sort::Bool
                | Sort::Int
                | Sort::Str
                | Sort::Symbol
                | Sort::Model
                | Sort::Set(_)
                | Sort::Seq(_)
                | Sort::Tuple(_)
                | Sort::Record(_)
                | Sort::Dynamic => {}
            }
        }
        if u.domain_seq_cap > 0 {
            u.rooms
                .reserve_set(&Sort::Set(Box::new(Sort::Int)), u.domain_seq_cap);
        }
        u.rooms.propagate_sets();
        u.build_seq_packs(program, layout, &static_sorts, symmetry);
        // set membership tables do not require compound function keys
        constants.append(&mut fun_keys);
        u.list_sets(
            layout,
            constants,
            &set_members,
            registers.set_integers.as_ref(),
            bounds,
            tree,
        )?;
        Ok(u)
    }

    /// Build one ordered universe per member sort, including compatible constants and every
    /// member, in `held`, of a set inside a value the layout lists
    fn list_sets(
        &mut self,
        layout: &LayoutPlan,
        constants: Vec<CanonValue>,
        held: &[(Sort, CanonValue)],
        integers: Option<&BTreeSet<i32>>,
        bounds: Vec<(Sort, ValInfo)>,
        tree: &Tree,
    ) -> Result<(), DeclineReason> {
        enum Domain {
            Known,
            Inferred,
        }
        let mut domains: Vec<(Sort, Vec<CanonValue>, Domain)> = Vec::new();
        layout.for_each_stored_bitset(&mut |elem, universe| {
            let atoms = Kind::of(elem).map(|k| k != Kind::Int && self.values(k).len() > 64);
            if !atoms.unwrap_or(true) || sorts::has_dynamic(elem) {
                return;
            }
            match domains.iter_mut().find(|(s, ..)| s == elem) {
                Some((_, held, _)) => held.extend_from_slice(universe),
                None => domains.push((elem.clone(), universe.to_vec(), Domain::Known)),
            }
        });
        // sets of integers are lists unless every integer any of them may hold is known
        let allow_ints = layout.view.is_none() && !layout.lists_integers();
        if let Some(ints) = integers.filter(|_| allow_ints) {
            let ints = ints.iter().map(|i| tree.int(*i));
            domains.push((Sort::Int, ints.collect(), Domain::Known));
        }
        for (elem, info) in bounds {
            if (elem == Sort::Int && !allow_ints)
                || domains.iter().any(|(s, ..)| s == &elem)
                || Kind::of(&elem)
                    .is_some_and(|k| k != Kind::Int && self.values(k).len() <= MAX_UNIVERSE)
            {
                continue;
            }
            if let Some(values) = info.finite(&elem, self, tree) {
                domains.push((elem, values, Domain::Inferred));
            }
        }
        if domains.is_empty() {
            return Ok(());
        }
        // a member's own sets are held over a universe of its form, so that one comes first
        domains.sort_by_key(|(s, ..)| depth(s));
        let mut parts = Vec::new();
        if domains.iter().any(|(s, ..)| Kind::of(s).is_none()) {
            constants.iter().for_each(|c| nested(c, &mut parts));
        }
        parts.sort_by_cached_key(|v| format!("{v:?}"));
        parts.dedup();
        let parts: Vec<_> = parts.into_iter().map(|v| (sorts::of_value(v), v)).collect();
        for (sort, mut values, domain) in domains {
            match Kind::of(&sort) {
                Some(Kind::Int) => values.extend_from_slice(&self.ints),
                Some(k) => values = self.values(k).to_vec(),
                None => values.extend(
                    (parts.iter())
                        .filter(|(s, _)| sorts::join(&sort, s) == sort)
                        .map(|(_, v)| (*v).clone())
                        .chain(
                            held.iter()
                                .filter(|(s, _)| *s == sort)
                                .map(|(_, v)| v.clone()),
                        ),
                ),
            }
            // An inferred product can contain incomparable values that never occur together.
            let values = match (domain, canonical(values, tree)) {
                (Domain::Inferred, Err(DeclineReason::IdentitySensitive { .. })) => continue,
                (_, result) => result?,
            };
            if values.is_empty() || values.len() > MAX_SET_BITS {
                continue;
            }
            let rep = Rep::of(&sort, self)?;
            let id = UniverseId(u32::try_from(self.listed.len()).unwrap_or(u32::MAX));
            let universe = Universe::new(id, sort, rep, values, self)
                .map_err(|e| unsupported(format!("a listed universe: {e}")))?;
            self.listed.extend(universe);
        }
        Ok(())
    }
}

/// The integers among `xs`, in order
pub fn ints(xs: &[CanonValue]) -> Vec<i64> {
    xs.iter()
        .filter_map(|v| match v.node() {
            Node::Int(i) => Some(i64::from(i)),
            Node::Bool(_)
            | Node::Str(_)
            | Node::Model(_)
            | Node::Set(_)
            | Node::Seq(_)
            | Node::Rec(_)
            | Node::Fun(_) => None,
        })
        .collect()
}

/// Every compound sort a function of `sort`, or inside it, has keys of
fn compound_domains(sort: &Sort, out: &mut Vec<Sort>) {
    match sort {
        Sort::Bottom
        | Sort::Bool
        | Sort::Int
        | Sort::Str
        | Sort::Symbol
        | Sort::Model
        | Sort::Dynamic => {}
        Sort::Set(e) | Sort::Seq(e) => compound_domains(e, out),
        Sort::Tuple(xs) => xs.iter().for_each(|x| compound_domains(x, out)),
        Sort::Record(fs) => fs.values().for_each(|x| compound_domains(x, out)),
        Sort::Variants(rows) => rows
            .iter()
            .flat_map(|fs| fs.values())
            .for_each(|x| compound_domains(x, out)),
        Sort::Function { dom, range } => {
            // a key's own functions come first, since its form names their universe
            compound_domains(dom, out);
            compound_domains(range, out);
            if Kind::of(dom).is_none() && !matches!(**dom, Sort::Dynamic) && !out.contains(dom) {
                out.push((**dom).clone());
            }
        }
    }
}

/// Every key of a function inside the constant `v`
fn function_keys(v: &CanonValue, out: &mut Vec<CanonValue>) {
    match v.node() {
        Node::Bool(_) | Node::Int(_) | Node::Str(_) | Node::Model(_) => {}
        Node::Set(xs) | Node::Seq(xs) => xs.iter().for_each(|x| function_keys(x, out)),
        Node::Rec(fs) => fs.iter().for_each(|(_, x)| function_keys(x, out)),
        Node::Fun(kv) => {
            for (k, x) in kv {
                function_keys(k, out);
                function_keys(x, out);
                out.push(k.clone());
            }
        }
    }
}

/// Every value inside the constant `v`, itself included
pub(in crate::pipeline::lower) fn nested<'v>(v: &'v CanonValue, out: &mut Vec<&'v CanonValue>) {
    out.push(v);
    match v.node() {
        Node::Bool(_) | Node::Int(_) | Node::Str(_) | Node::Model(_) => {}
        Node::Set(xs) | Node::Seq(xs) => xs.iter().for_each(|x| nested(x, out)),
        Node::Rec(fs) => fs.iter().for_each(|(_, x)| nested(x, out)),
        Node::Fun(kv) => kv.iter().for_each(|(k, x)| {
            nested(k, out);
            nested(x, out);
        }),
    }
}

/// How many sorts nest in `sort`
pub(in crate::pipeline::lower) fn depth(sort: &Sort) -> usize {
    let below = match sort {
        Sort::Bottom
        | Sort::Bool
        | Sort::Int
        | Sort::Str
        | Sort::Symbol
        | Sort::Model
        | Sort::Dynamic => {
            return 0;
        }
        Sort::Set(e) | Sort::Seq(e) => depth(e),
        Sort::Tuple(xs) => xs.iter().map(depth).max().unwrap_or(0),
        Sort::Record(fs) => fs.values().map(depth).max().unwrap_or(0),
        Sort::Variants(rows) => (rows.iter())
            .flat_map(|fs| fs.values().map(depth))
            .max()
            .unwrap_or(0),
        Sort::Function { dom, range } => depth(dom).max(depth(range)),
    };
    below + 1
}

/// Every key a layout's functions may have
fn repr_keys(r: &VarRepr, out: &mut Vec<CanonValue>) {
    match r {
        VarRepr::Function { keys, range }
        | VarRepr::Map {
            universe: keys,
            range,
        } => {
            out.extend(keys.iter().cloned());
            repr_keys(range, out);
        }
        VarRepr::Tuple(xs) => xs.iter().for_each(|x| repr_keys(x, out)),
        VarRepr::Record(fs) => fs.iter().for_each(|(_, x)| repr_keys(x, out)),
        VarRepr::SparseSet { elem, .. } | VarRepr::Seq { elem, .. } => repr_keys(elem, out),
        VarRepr::Bool
        | VarRepr::Int { .. }
        | VarRepr::Enum { .. }
        | VarRepr::BitSet { .. }
        | VarRepr::Interned => {}
    }
}

/// Calls `f` on `v`, held in the register form of `sort`, and on every part of it with the
/// sort whose form [`Rep::konst`] holds that part in. That is the sort at the part's place in
/// `sort`, which joins every value there and may be wider than the part's own
pub(in crate::pipeline::lower) fn held_parts(
    sort: &Sort,
    v: &CanonValue,
    f: &mut dyn FnMut(&Sort, &CanonValue),
) {
    f(sort, v);
    match (sort, v.node()) {
        (_, Node::Bool(_) | Node::Int(_) | Node::Str(_) | Node::Model(_)) => {}
        (Sort::Set(e), Node::Set(xs)) | (Sort::Seq(e), Node::Seq(xs)) => {
            xs.iter().for_each(|x| held_parts(e, x, f));
        }
        (Sort::Tuple(ts), Node::Seq(xs)) if ts.len() == xs.len() => {
            ts.iter().zip(xs).for_each(|(t, x)| held_parts(t, x, f));
        }
        (Sort::Record(_) | Sort::Variants(_), Node::Rec(xs)) => {
            let row = sorts::rows(sort).iter().find(|row| {
                row.len() == xs.len() && xs.iter().all(|(n, _)| row.contains_key(n.as_str()))
            });
            for (n, x) in xs {
                match row.and_then(|row| row.get(n.as_str())) {
                    Some(t) => held_parts(t, x, f),
                    None => held_parts(&sorts::of_value(x), x, f),
                }
            }
        }
        (Sort::Function { dom, range }, Node::Fun(kvs)) => {
            for (k, x) in kvs {
                held_parts(dom, k, f);
                held_parts(range, x, f);
            }
        }
        // a value of another shape than its sort is held whole, and its parts in their own forms
        (_, Node::Set(xs) | Node::Seq(xs)) => {
            (xs.iter()).for_each(|x| held_parts(&sorts::of_value(x), x, f));
        }
        (_, Node::Rec(fs)) => {
            (fs.iter()).for_each(|(_, x)| held_parts(&sorts::of_value(x), x, f));
        }
        (_, Node::Fun(kvs)) => {
            for (k, x) in kvs {
                held_parts(&sorts::of_value(k), k, f);
                held_parts(&sorts::of_value(x), x, f);
            }
        }
    }
}

/// What a layout stores at one place, whose register form must hold all of it
pub(in crate::pipeline::lower) enum Stored<'r> {
    /// A value the layout lists: an enumeration's, a bit set's possible member or a function's key
    Value(&'r CanonValue),
    /// A set of at most this many members
    Members(u32),
    /// A sequence of at most `max_len` elements stored as `elem`
    Elements { max_len: u32, elem: &'r VarRepr },
}

/// Calls `f` on everything a variable of sort `sort` stored as `repr` holds, with the sort at
/// its place, for which [`super::super::state::Field::fits_rep`] requires a register form
pub(in crate::pipeline::lower) fn stored_parts(
    sort: &Sort,
    repr: &VarRepr,
    f: &mut dyn FnMut(&Sort, Stored<'_>),
) {
    match repr {
        VarRepr::Bool | VarRepr::Int { .. } | VarRepr::Interned => {}
        VarRepr::Enum { values, .. } => values.iter().for_each(|v| f(sort, Stored::Value(v))),
        VarRepr::BitSet { universe, .. } => {
            if let Sort::Set(e) = sort {
                let members = universe.len().try_into().unwrap_or(u32::MAX);
                f(sort, Stored::Members(members));
                universe.iter().for_each(|v| f(e, Stored::Value(v)));
            }
        }
        VarRepr::SparseSet { cap, elem } => {
            if let Sort::Set(e) = sort {
                f(sort, Stored::Members(*cap));
                stored_parts(e, elem, f);
            }
        }
        VarRepr::Seq { max_len, elem, .. } => {
            if let Sort::Seq(e) = sort {
                let max_len = *max_len;
                f(sort, Stored::Elements { max_len, elem });
                if max_len > 0 && **e != Sort::Bottom {
                    stored_parts(e, elem, f);
                }
            }
        }
        VarRepr::Function { keys, range }
        | VarRepr::Map {
            universe: keys,
            range,
        } => {
            if let Sort::Function { dom, range: e } = sort {
                keys.iter().for_each(|k| f(dom, Stored::Value(k)));
                stored_parts(e, range, f);
            } else if let Sort::Tuple(xs) = sort {
                xs.iter().for_each(|x| stored_parts(x, range, f));
            }
        }
        VarRepr::Tuple(rs) => {
            if let Sort::Tuple(xs) = sort {
                xs.iter().zip(rs).for_each(|(x, r)| stored_parts(x, r, f));
            } else if let Sort::Function { range, .. } = sort {
                rs.iter().for_each(|r| stored_parts(range, r, f));
            }
        }
        VarRepr::Record(rs) => {
            if let Sort::Record(fs) = sort {
                for (n, r) in rs {
                    if let Some(x) = fs.get(n) {
                        stored_parts(x, r, f);
                    }
                }
            }
        }
    }
}

pub(in crate::pipeline::lower) fn variant_domain(
    ranks: impl Iterator<Item = Option<u32>>,
) -> Result<(usize, Vec<u32>), DeclineReason> {
    let mut ranks = ranks
        .collect::<Option<Vec<_>>>()
        .ok_or_else(|| unsupported("missing variant field rank".into()))?;
    ranks.sort_unstable();
    Ok((ranks.len(), ranks))
}

fn variant_names(sort: &Sort) -> Vec<&String> {
    match sort {
        Sort::Variants(rows) => rows
            .iter()
            .flat_map(|row| row.keys().chain(row.values().flat_map(variant_names)))
            .collect(),
        Sort::Set(s) | Sort::Seq(s) => variant_names(s),
        Sort::Tuple(xs) => xs.iter().flat_map(variant_names).collect(),
        Sort::Record(fs) => fs.values().flat_map(variant_names).collect(),
        Sort::Function { dom, range } => {
            let mut names = variant_names(dom);
            names.extend(variant_names(range));
            names
        }
        Sort::Bottom
        | Sort::Int
        | Sort::Bool
        | Sort::Str
        | Sort::Symbol
        | Sort::Model
        | Sort::Dynamic => Vec::new(),
    }
}

/// Every scalar inside `v` and the field names needed to compare records
pub(in crate::pipeline::lower) fn scalars(
    v: &CanonValue,
    out: &mut Vec<CanonValue>,
    fields: &mut std::collections::BTreeSet<String>,
) {
    match v.node() {
        Node::Bool(_) | Node::Int(_) | Node::Str(_) | Node::Model(_) => out.push(v.clone()),
        Node::Set(xs) | Node::Seq(xs) => xs.iter().for_each(|x| scalars(x, out, fields)),
        Node::Rec(fs) => fs.iter().for_each(|(key, x)| {
            fields.insert(key.as_str().to_owned());
            scalars(x, out, fields)
        }),
        Node::Fun(kv) => kv.iter().for_each(|(k, x)| {
            scalars(k, out, fields);
            scalars(x, out, fields);
        }),
    }
}

/// Every value a layout representation names
fn repr_values(r: &VarRepr, add: &mut impl FnMut(&CanonValue)) {
    match r {
        VarRepr::Enum { values, .. } => values.iter().for_each(add),
        VarRepr::BitSet { universe, .. } => universe.iter().for_each(add),
        VarRepr::Function { keys, range }
        | VarRepr::Map {
            universe: keys,
            range,
        } => {
            keys.iter().for_each(&mut *add);
            repr_values(range, add);
        }
        VarRepr::Tuple(xs) => xs.iter().for_each(|x| repr_values(x, add)),
        VarRepr::Record(fs) => fs.iter().for_each(|(_, x)| repr_values(x, add)),
        VarRepr::SparseSet { elem, .. } | VarRepr::Seq { elem, .. } => repr_values(elem, add),
        VarRepr::Bool | VarRepr::Int { .. } | VarRepr::Interned => {}
    }
}

/// The temporaries of `p` read only as the set of a membership test
pub fn tested_sets(p: &CoreProgram) -> HashSet<TempId> {
    let mut tests = HashSet::new();
    let mut other = HashSet::new();
    visit_program(p, &mut |seen| {
        if let Seen::Val(CoreVal::Dynamic(t, _), role) = seen {
            match role {
                Use::MembershipSet => tests.insert(*t),
                Use::Key | Use::Value => other.insert(*t),
            };
        }
    });
    tests.retain(|id| !other.contains(id));
    tests
}
