//! The walk that lists every value a run can meet at each sort, before any form is chosen

use std::collections::{BTreeSet, HashMap, HashSet};

use warpspec_value::LIST_LIMIT;
use warpspec_value::canon::{CanonValue, Node, Tree};

use super::super::compare::Compared;
use super::super::mask::{Universe, UniverseId};
use super::bounds::ValInfo;
use super::capacity::{Rooms, Transfer};
use super::flow::{collect_bounds, visit_program};
use super::{Compounds, Kind, Rep, Universes, index};
use crate::pipeline::analysis::MAX_SET_BITS;
use crate::pipeline::core_ir::visit::{Seen, Use};
use crate::pipeline::core_ir::{
    Collect, CoreBinOp, CoreExpr, CoreProgram, CoreUnOp, CoreVal, Domain, SetSource, Sort, TempId,
};
use crate::pipeline::schema::{SetForm, Stored, StoredForm, StoredLayout};
use crate::pipeline::specialize::{Registers, sorts};
use crate::pipeline::symmetry::Group;
use crate::pipeline::types::{DeclineReason, DeclineRule, INT_SET, LayoutPlan, LowerError};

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
        symmetry: Option<&Group>,
        registers: &Registers,
    ) -> Result<Self, LowerError> {
        let mut seen: Vec<CanonValue> = Vec::new();
        // a permutation may move a value the layout holds to one the model never names
        seen.extend(symmetry.into_iter().flat_map(Group::atoms).cloned());
        let mut fields = std::collections::BTreeSet::new();
        let mut rooms = Rooms::default();
        let mut set_members = Vec::new();
        let mut fun_keys = Vec::new();
        let stored = layout.stored()?;
        for slot in stored.slots() {
            rooms.layout(slot);
            slot.each_part(&mut |part| {
                if let StoredForm::Function { keys, .. } = part.form() {
                    fun_keys.extend_from_slice(keys);
                }
                // a value a layout lists may hold sequences and sets the runtime must also
                // represent
                let (place, values) = part.listed();
                for v in values {
                    scalars(v, &mut seen, &mut fields);
                    rooms.constant(v);
                    function_keys(v, &mut fun_keys);
                    held_parts(place, v, &mut |sort, v| {
                        if let (Sort::Set(elem), Node::Set(xs)) = (sort, v.node()) {
                            set_members.extend(xs.iter().map(|x| ((**elem).clone(), x.clone())));
                        }
                    });
                }
            });
        }
        let tested = tested_sets(program);
        let mut domain_seq_sorts: Vec<Sort> = Vec::new();
        let mut computes_whole = false;
        let mut static_sorts = Vec::new();
        let mut constant_functions = Vec::new();
        let mut constants = Vec::new();
        let mut inserted: Vec<(Sort, HashSet<CanonValue>)> = Vec::new();
        let mut tables: Vec<CanonValue> = Vec::new();
        visit_program(program, &mut |seen_now| match seen_now {
            Seen::Val(CoreVal::Static(c), Use::Domain | Use::MembershipSet) if is_table(c) => {
                if !tables.contains(c) {
                    tables.push(c.clone());
                }
            }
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
            Seen::Let(dst, sort, expr) => match expr {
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
                CoreExpr::Put {
                    base,
                    key,
                    value,
                    domain,
                } => {
                    rooms.reserve_fun(sort, domain.most as usize);
                    rooms.flow(&sorts::of(base), sort);
                    if let Sort::Function { dom, range } = sort {
                        rooms.flow(&sorts::of(key), dom);
                        rooms.flow(&sorts::of(value), range);
                    }
                }
                CoreExpr::Insert { base, key, value } => {
                    match inserted.iter_mut().find(|(s, _)| s == sort) {
                        Some((_, keys)) => {
                            keys.insert(key.clone());
                        }
                        None => inserted.push((sort.clone(), HashSet::from([key.clone()]))),
                    }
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
                    // a key is compared with the length of a sequence, whose domain is not built
                    if matches!(s, Sort::Seq(_))
                        && !tested.contains(&dst)
                        && !domain_seq_sorts.contains(&s)
                    {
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
        // a function built a known key at a time has some of those its sort is given
        for (sort, keys) in &inserted {
            rooms.reserve_fun(sort, keys.len());
        }
        for table in &tables {
            let sort = sorts::of_value(table);
            static_sorts.push(sort.clone());
            constant_functions.push(sort);
            for row in rows(table) {
                rooms.constant(row);
                function_keys(row, &mut fun_keys);
                row_parts(row, &mut seen, &mut fields, &mut constants);
            }
        }
        // DOMAIN lists every key a function of its sort may have in the form of that sort
        let mut doms: Vec<&Sort> = Vec::new();
        for sort in &program.temps {
            if let Sort::Function { dom, .. } = sort
                && !doms.contains(&&**dom)
            {
                doms.push(dom);
            }
        }
        for dom in doms {
            for key in &fun_keys {
                if sorts::join(dom, &sorts::of_value(key)) == *dom {
                    rooms.constant_as(dom, key, Transfer::Both);
                }
            }
        }
        let bounds = collect_bounds(program, &stored, &mut rooms, registers.joined);
        rooms.propagate_sequences();
        rooms.propagate_functions();
        let domain_seq_cap = domain_seq_sorts
            .iter()
            .map(|s| rooms.seq_cap(s))
            .max()
            .unwrap_or(0);
        if !domain_seq_sorts.is_empty() {
            seen.extend(
                (1..=domain_seq_cap).map(|i| tree.int(i32::try_from(i).unwrap_or(i32::MAX))),
            );
        }
        for name in program
            .temps
            .iter()
            .chain(stored.slots().map(Stored::sort))
            .chain(&static_sorts)
            .flat_map(variant_names)
        {
            if let Some(n) = tree.names().get(name) {
                seen.push(tree.str(n).map_err(|_| {
                    DeclineRule::IncompatibleRegisterForm.with_detail("unranked record key")
                })?);
            }
        }
        let needs_arena = (stored.vars().iter()).any(|v| sorts::has_dynamic(v.sort()))
            || layout.schema.uses_intern
            || layout.view.as_ref().is_some_and(|v| v.uses_intern)
            || computes_whole
            || program.temps.iter().any(sorts::has_dynamic);
        // resolved records can be compared as functions, whose keys use startup order
        if needs_arena {
            for key in fields {
                if let Some(n) = tree.names().get(&key) {
                    seen.push(tree.str(n).map_err(|_| {
                        DeclineRule::IncompatibleRegisterForm.with_detail("unranked record key")
                    })?);
                }
            }
        }
        // the values of one kind once each, in an order TLC agrees with on every two it orders. A
        // comparison TLC stops at is the business of the operation that makes it
        let of_kind = |xs: &[CanonValue], k| {
            let xs: Vec<_> = (xs.iter())
                .filter(|v| Kind::of_value(v) == Some(k))
                .cloned()
                .collect();
            tree.listed(&xs)
        };
        let mut u = Universes {
            compared: Compared::default(),
            seed: needs_arena
                .then(|| std::cell::RefCell::new(super::super::arena::Seed::new(names))),
            bools: vec![tree.bool(false), tree.bool(true)],
            ints: Vec::new(),
            int_keys: of_kind(&fun_keys, Kind::Int),
            strs: Vec::new(),
            models: Vec::new(),
            symbols: Vec::new(),
            compounds: Vec::new(),
            listed: Vec::new(),
            key_tables: Vec::new(),
            slot_tables: Default::default(),
            tables: Vec::new(),
            rooms,
            packed_seqs: Vec::new(),
            seq_packs: HashMap::new(),
            domain_seq_cap,
        };
        for k in [Kind::Int, Kind::Str, Kind::Model] {
            *u.values_mut(k) = of_kind(&seen, k);
        }
        if (stored.vars().iter()).any(|v| sorts::contains(v.sort(), &Sort::Symbol)) {
            // the register conversion keeps model ranks and offsets string ranks
            let symbols: Vec<_> = u.models.iter().chain(&u.strs).cloned().collect();
            if tree.listed(&symbols) != symbols {
                return Err(DeclineRule::IncompatibleRegisterForm
                    .with_detail("mixed symbols without a common order")
                    .into());
            }
            index(symbols.len()).map_err(|_| {
                DeclineRule::LoweringCapacityLimit.with_detail("too many scalar symbols")
            })?;
            u.symbols = symbols;
        }
        let mut domains = Vec::new();
        for sort in program
            .temps
            .iter()
            .chain(stored.slots().map(Stored::sort))
            .chain(&constant_functions)
        {
            compound_domains(sort, &mut domains);
        }
        for sort in domains {
            if sorts::has_dynamic(&sort) {
                return Err(DeclineReason::IdentitySensitive {
                    op: None,
                    expr: None,
                    why: "a function on compound keys TLC may compare by receiver".into(),
                }
                .into());
            }
            let keys: Vec<_> = fun_keys
                .iter()
                .filter(|v| sorts::join(&sort, &sorts::of_value(v)) == sort)
                .cloned()
                .collect();
            let keys = tree.listed(&keys);
            u.compounds.push(Compounds { sort, keys });
        }
        // DOMAIN of a function or a variant record yields its whole domain, which a temporary of
        // the domain's set sort must hold even where a smaller listed set placed that sort
        for sort in &program.temps {
            match sort {
                Sort::Function { dom, .. } => {
                    if let Some(k) = u.keys_of(dom) {
                        let n = u.rooms.fun_cap(sort, u.keys(k).len());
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
        u.build_seq_packs(program, &stored, &static_sorts, symmetry);
        // set membership tables do not require compound function keys
        constants.append(&mut fun_keys);
        u.list_sets(&stored, constants, &set_members, registers, bounds, tree)?;
        u.index_keys().map_err(|e| {
            DeclineRule::LoweringCapacityLimit.with_detail(format!("the keys of a function: {e}"))
        })?;
        tables.iter().try_for_each(|t| u.add_table(t))?;
        Ok(u)
    }

    /// The most members the sets of `elem` computed on the way may be drawn from for bits to hold
    /// them. A set of more members than a list holds has bits instead, where those take no more
    /// room than the list would
    fn universe_room(&self, elem: &Sort) -> usize {
        let listed = self.rooms.set_cap(&Sort::Set(Box::new(elem.clone()))) as usize;
        if listed <= MAX_SET_BITS {
            return INT_SET;
        }
        (listed.saturating_mul(super::super::mask::WORD)).min(LIST_LIMIT as usize)
    }

    /// Lays out the members of the known set `set` as constant tables
    fn add_table(&mut self, set: &CanonValue) -> Result<(), DeclineReason> {
        let sort = sorts::elem(&sorts::of_value(set));
        let rep = Rep::of(&sort, self)?;
        let at = u32::try_from(self.tables.len()).unwrap_or(u32::MAX);
        let id = UniverseId(super::super::mask::TABLES.saturating_add(at));
        let table = Universe::new(id, sort, rep, rows(set).to_vec(), self)
            .map_err(|e| {
                DeclineRule::LoweringCapacityLimit
                    .with_detail(format!("a table of a known set: {e}"))
            })?
            .ok_or_else(|| {
                DeclineRule::LoweringCapacityLimit
                    .with_detail("a table of a known set whose members no column holds")
            })?;
        self.tables.push(table);
        Ok(())
    }

    /// Build one ordered universe per member sort, including compatible constants and every
    /// member, in `held`, of a set inside a value the layout lists
    fn list_sets(
        &mut self,
        layout: &StoredLayout<'_>,
        constants: Vec<CanonValue>,
        held: &[(Sort, CanonValue)],
        registers: &Registers,
        bounds: Vec<(Sort, ValInfo)>,
        tree: &Tree,
    ) -> Result<(), DeclineReason> {
        enum Domain {
            Known,
            Inferred,
        }
        let mut domains: Vec<(Sort, Vec<CanonValue>, Domain)> = Vec::new();
        let atoms = self.atoms();
        let mut stored: Vec<&Sort> = Vec::new();
        for slot in layout.slots() {
            slot.each_part(&mut |part| {
                if let StoredForm::Bits { elem, .. } = part.form()
                    && !stored.contains(elem)
                {
                    stored.push(elem);
                }
            });
        }
        for elem in stored {
            match layout.set_form(elem, atoms) {
                SetForm::Bits(universes) => {
                    domains.push((elem.clone(), universes.concat(), Domain::Known));
                }
                SetForm::Word | SetForm::Integers | SetForm::Unstored | SetForm::Members => {}
            }
        }
        if let Some(ints) = &registers.set_integers {
            match layout.set_form(&Sort::Int, atoms) {
                SetForm::Integers | SetForm::Unstored => {
                    let run = usize::try_from(i64::from(ints.most) - i64::from(ints.least));
                    if let Some(listed) = &ints.listed {
                        let listed = listed.iter().map(|i| tree.int(*i));
                        domains.push((Sort::Int, listed.collect(), Domain::Known));
                    } else if run.is_ok_and(|run| run < self.universe_room(&Sort::Int)) {
                        let run = (ints.least..=ints.most).map(|i| tree.int(i));
                        domains.push((Sort::Int, run.collect(), Domain::Known));
                    }
                }
                SetForm::Word | SetForm::Bits(_) | SetForm::Members => {}
            }
        }
        for (elem, info) in &bounds {
            if domains.iter().any(|(s, ..)| s == elem) {
                continue;
            }
            match layout.set_form(elem, atoms) {
                SetForm::Unstored => {
                    if let Some(values) = info.finite(elem, self, tree, self.universe_room(elem)) {
                        domains.push((elem.clone(), values, Domain::Inferred));
                    }
                }
                SetForm::Word | SetForm::Bits(_) | SetForm::Integers | SetForm::Members => {}
            }
        }
        // a constant of more members than a list holds is a universe of its own, where no set of its
        // sort is computed, which could hold another value
        for set in &constants {
            let (Sort::Set(elem), Node::Set(xs)) = (sorts::of_value(set), set.node()) else {
                continue;
            };
            if xs.len() > MAX_SET_BITS
                && !domains.iter().any(|(s, ..)| *s == *elem)
                && !bounds.iter().any(|(s, _)| *s == *elem)
                && matches!(layout.set_form(&elem, atoms), SetForm::Unstored)
            {
                domains.push((*elem, xs.to_vec(), Domain::Inferred));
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
            let values = match domain {
                Domain::Known => covering(&sort, &values, &registers.set_members, tree),
                Domain::Inferred => tree.listed(&values),
            };
            if values.is_empty() || values.len() > self.universe_room(&sort).max(MAX_SET_BITS) {
                continue;
            }
            let rep = Rep::of(&sort, self)?;
            let id = UniverseId(u32::try_from(self.listed.len()).unwrap_or(u32::MAX));
            let universe = Universe::new(id, sort, rep, values, self).map_err(|e| {
                DeclineRule::LoweringCapacityLimit.with_detail(format!("a listed universe: {e}"))
            })?;
            self.listed.extend(universe);
        }
        Ok(())
    }
}

/// The members `stored` some state variable's sets hold, with those a set computed on the way
/// may hold besides where a set of bits has room for both. A member left out stops the run that
/// computes it
fn covering(
    sort: &Sort,
    stored: &[CanonValue],
    computed: &[(Sort, Vec<CanonValue>)],
    tree: &Tree,
) -> Vec<CanonValue> {
    let stored = tree.listed(stored);
    let listed: HashSet<&CanonValue> = stored.iter().collect();
    let besides: Vec<CanonValue> = (computed.iter())
        .filter(|(s, _)| s == sort)
        .flat_map(|(_, members)| members)
        .filter(|v| !listed.contains(v) && sorts::join(sort, &sorts::of_value(v)) == *sort)
        .cloned()
        .collect();
    if stored.len() + besides.len() > MAX_SET_BITS {
        return stored;
    }
    tree.listed(&[&stored[..], &besides].concat())
}

/// Whether the integers `xs`, in order, leave none out between the first and the last
pub(in crate::pipeline::lower) fn contiguous(xs: &[i64]) -> bool {
    xs.windows(2).all(|w| w[1] == w[0] + 1)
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
            | Node::Unsorted(_)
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
        Node::Set(xs) | Node::Unsorted(xs) | Node::Seq(xs) => {
            xs.iter().for_each(|x| function_keys(x, out))
        }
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
pub(super) fn nested<'v>(v: &'v CanonValue, out: &mut Vec<&'v CanonValue>) {
    out.push(v);
    match v.node() {
        Node::Bool(_) | Node::Int(_) | Node::Str(_) | Node::Model(_) => {}
        Node::Set(xs) | Node::Unsorted(xs) | Node::Seq(xs) => {
            xs.iter().for_each(|x| nested(x, out))
        }
        Node::Rec(fs) => fs.iter().for_each(|(_, x)| nested(x, out)),
        Node::Fun(kv) => kv.iter().for_each(|(k, x)| {
            nested(k, out);
            nested(x, out);
        }),
    }
}

/// How many sorts nest in `sort`
pub(super) fn depth(sort: &Sort) -> usize {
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

/// Calls `f` on `v`, held in the register form of `sort`, and on every part of it with the
/// sort whose form [`Rep::konst`] holds that part in. That is the sort at the part's place in
/// `sort`, which joins every value there and may be wider than the part's own
pub(super) fn held_parts(sort: &Sort, v: &CanonValue, f: &mut dyn FnMut(&Sort, &CanonValue)) {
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
        (_, Node::Set(xs) | Node::Unsorted(xs) | Node::Seq(xs)) => {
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

pub(super) fn variant_domain(
    ranks: impl Iterator<Item = Option<u32>>,
) -> Result<(usize, Vec<u32>), DeclineReason> {
    let mut ranks = ranks.collect::<Option<Vec<_>>>().ok_or_else(|| {
        DeclineRule::IncompatibleRegisterForm.with_detail("missing variant field rank")
    })?;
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

/// Whether the known set `set` has more members than a register holds
fn is_table(set: &CanonValue) -> bool {
    rows(set).len() > MAX_SET_BITS
}

/// The members of `set`
fn rows(set: &CanonValue) -> &[CanonValue] {
    match set.node() {
        Node::Set(xs) => xs,
        Node::Bool(_)
        | Node::Int(_)
        | Node::Str(_)
        | Node::Model(_)
        | Node::Unsorted(_)
        | Node::Seq(_)
        | Node::Rec(_)
        | Node::Fun(_) => &[],
    }
}

/// The parts of the table row `v` its columns need a place for. A column holds an integer as it
/// is, so only one inside a set or a function joins the integers sets are held over
fn row_parts(
    v: &CanonValue,
    seen: &mut Vec<CanonValue>,
    fields: &mut BTreeSet<String>,
    sets: &mut Vec<CanonValue>,
) {
    match v.node() {
        Node::Int(_) => {}
        Node::Bool(_) | Node::Str(_) | Node::Model(_) => {
            // rows repeat few atoms
            if !seen.contains(v) {
                seen.push(v.clone());
            }
        }
        Node::Seq(xs) => xs.iter().for_each(|x| row_parts(x, seen, fields, sets)),
        Node::Rec(fs) => fs.iter().for_each(|(key, x)| {
            if !fields.contains(key.as_str()) {
                fields.insert(key.as_str().to_owned());
            }
            row_parts(x, seen, fields, sets);
        }),
        Node::Set(_) | Node::Unsorted(_) | Node::Fun(_) => {
            scalars(v, seen, fields);
            sets.push(v.clone());
        }
    }
}

/// Every scalar inside `v` and the field names needed to compare records
pub(super) fn scalars(v: &CanonValue, out: &mut Vec<CanonValue>, fields: &mut BTreeSet<String>) {
    match v.node() {
        Node::Bool(_) | Node::Int(_) | Node::Str(_) | Node::Model(_) => out.push(v.clone()),
        Node::Set(xs) | Node::Unsorted(xs) | Node::Seq(xs) => {
            xs.iter().for_each(|x| scalars(x, out, fields))
        }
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

/// The temporaries of `p` read only as the set of a membership test
pub fn tested_sets(p: &CoreProgram) -> HashSet<TempId> {
    let mut tests = HashSet::new();
    let mut other = HashSet::new();
    visit_program(p, &mut |seen| {
        if let Seen::Val(CoreVal::Dynamic(t, _), role) = seen {
            match role {
                Use::MembershipSet => tests.insert(*t),
                Use::Key | Use::Value | Use::Domain => other.insert(*t),
            };
        }
    });
    tests.retain(|id| !other.contains(id));
    tests
}
