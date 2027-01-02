//! TLC's disjunctive normal form of its liveness formula (`LNConj.toDNF`, `LNDisj.toDNF`)
//! and the classification of each disjunct (`Liveness.classifyExpr`, `processLiveness`)

use crate::gba::{MAX_NODES, R};
use crate::tf::Tf;

pub(crate) fn too_many() -> String {
    format!("liveness DNF has more than {MAX_NODES} disjuncts")
}

/// What `toDNF` returns. A conjunction of one disjunct keeps its operands' singleton
/// disjunctions inside it, which an enclosing disjunction does not open. Each leaf carries
/// the origins of the parts it was built from
#[derive(Clone)]
enum Dnf {
    Leaf(Tf, Vec<usize>),
    Conj(Vec<Dnf>),
    Disj(Vec<Dnf>),
}

/// The origin of a part no check owns
pub(crate) const NO_ORIGIN: usize = usize::MAX;

/// A formula whose top-level junctions keep their parts' origins
pub(crate) enum Owned {
    Leaf(Tf, usize),
    Conj(Vec<Owned>),
    Disj(Vec<Owned>),
}

impl Owned {
    /// `f` with every leaf of origin `origin`
    pub fn of(f: Tf, origin: usize) -> Owned {
        match f {
            Tf::And(xs) => Owned::Conj(xs.into_iter().map(|x| Owned::of(x, origin)).collect()),
            Tf::Or(xs) => Owned::Disj(xs.into_iter().map(|x| Owned::of(x, origin)).collect()),
            f => Owned::Leaf(f, origin),
        }
    }

    /// The simplified conjunction or disjunction of `xs`, which are simplified themselves
    pub fn join(xs: Vec<Owned>, and: bool) -> Owned {
        let mut out = Vec::with_capacity(xs.len());
        for x in xs {
            match x {
                Owned::Leaf(Tf::Bool(b), _) if b == and => {}
                Owned::Leaf(Tf::Bool(b), o) => return Owned::Leaf(Tf::Bool(b), o),
                Owned::Conj(ys) if and => out.extend(ys),
                Owned::Disj(ys) if !and => out.extend(ys),
                x => out.push(x),
            }
        }
        match out.len() {
            0 => Owned::Leaf(Tf::Bool(and), NO_ORIGIN),
            1 => out.pop().expect("one operand"),
            _ if and => Owned::Conj(out),
            _ => Owned::Disj(out),
        }
    }
}

fn ae_body(f: &Tf) -> Option<&Tf> {
    match f {
        Tf::Always(x) => match &**x {
            Tf::Eventually(body) => Some(body),
            _ => None,
        },
        _ => None,
    }
}

fn ea_body(f: &Tf) -> Option<&Tf> {
    match f {
        Tf::Eventually(x) => match &**x {
            Tf::Always(body) => Some(body),
            _ => None,
        },
        _ => None,
    }
}

fn add_disj(out: &mut Vec<Tf>, f: Tf) {
    match f {
        Tf::Or(xs) => xs.into_iter().for_each(|x| add_disj(out, x)),
        f => out.push(f),
    }
}

fn add_conj(out: &mut Vec<Tf>, f: Tf) {
    match f {
        Tf::And(xs) => xs.into_iter().for_each(|x| add_conj(out, x)),
        f => out.push(f),
    }
}

fn junction(mut xs: Vec<Tf>, join: fn(Vec<Tf>) -> Tf) -> Tf {
    if xs.len() == 1 {
        xs.pop().expect("one operand")
    } else {
        join(xs)
    }
}

fn flatten(f: Tf) -> Tf {
    match f {
        Tf::And(xs) => {
            let mut out = Vec::with_capacity(xs.len());
            xs.into_iter().for_each(|x| add_conj(&mut out, flatten(x)));
            junction(out, Tf::And)
        }
        Tf::Or(xs) => {
            let mut out = Vec::with_capacity(xs.len());
            xs.into_iter().for_each(|x| add_disj(&mut out, flatten(x)));
            junction(out, Tf::Or)
        }
        Tf::Always(x) => Tf::Always(Box::new(flatten(*x))),
        Tf::Eventually(x) => Tf::Eventually(Box::new(flatten(*x))),
        leaf => leaf,
    }
}

impl Dnf {
    fn of(f: &Owned, tick: &mut dyn FnMut() -> R<()>) -> R<Dnf> {
        tick()?;
        match f {
            Owned::Disj(xs) => {
                let (mut res, mut ae, mut owners) = (Vec::new(), Vec::new(), Vec::new());
                for x in xs {
                    for d in Dnf::of(x, tick)?.choices() {
                        if let Dnf::Leaf(f, o) = &d
                            && let Some(body) = ae_body(f)
                        {
                            add_disj(&mut ae, body.clone());
                            owners.extend(o);
                        } else {
                            res.push(d);
                        }
                    }
                    if res.len() > MAX_NODES {
                        return Err(too_many());
                    }
                }
                if !ae.is_empty() {
                    let body = junction(ae, Tf::Or);
                    let all = Tf::Always(Box::new(Tf::Eventually(Box::new(body))));
                    res.push(Dnf::Leaf(all, owners));
                }
                Ok(Dnf::Disj(res))
            }
            Owned::Conj(xs) => {
                let (nes, total) = Dnf::factors(xs, tick)?;
                if total == 1 {
                    return Ok(Dnf::Conj(nes));
                }
                if total > MAX_NODES {
                    return Err(too_many());
                }
                let mut res: Vec<Vec<Dnf>> = vec![Vec::new()];
                for d in nes {
                    let choices = d.choices();
                    let mut next = Vec::with_capacity(res.len() * choices.len());
                    for prefix in &res {
                        for c in &choices {
                            tick()?;
                            let mut term = prefix.clone();
                            term.push(c.clone());
                            next.push(term);
                        }
                    }
                    res = next;
                }
                Ok(Dnf::Disj(res.into_iter().map(Dnf::Conj).collect()))
            }
            Owned::Leaf(f, o) => Ok(Dnf::Leaf(f.clone(), vec![*o])),
        }
    }

    /// The operands of a conjunction's product and how many disjuncts it has
    fn factors(xs: &[Owned], tick: &mut dyn FnMut() -> R<()>) -> R<(Vec<Dnf>, usize)> {
        let mut nes = Vec::with_capacity(xs.len());
        let mut total = 1usize;
        for x in xs {
            match Dnf::of(x, tick)? {
                Dnf::Conj(cs) => nes.extend(cs),
                d => {
                    if let Dnf::Disj(ds) = &d {
                        total = total.saturating_mul(ds.len());
                    }
                    nes.push(d);
                }
            }
        }
        Ok((nes, total))
    }

    fn choices(self) -> Vec<Dnf> {
        match self {
            Dnf::Disj(ds) => ds,
            d => vec![d],
        }
    }

    fn into_tf(self, origins: &mut Vec<usize>) -> Tf {
        match self {
            Dnf::Leaf(f, o) => {
                origins.extend(o.into_iter().filter(|&o| o != NO_ORIGIN));
                f
            }
            Dnf::Conj(xs) => Tf::And(xs.into_iter().map(|x| x.into_tf(origins)).collect()),
            Dnf::Disj(xs) => Tf::Or(xs.into_iter().map(|x| x.into_tf(origins)).collect()),
        }
    }

    fn into_pem(self) -> Pem {
        let mut origins = Vec::new();
        let mut pem = Pem::of(flatten(self.into_tf(&mut origins)));
        pem.origins = origins;
        pem
    }

    /// A conjunct of a product, where TRUE adds nothing
    fn into_factor(self) -> Pem {
        let mut pem = self.into_pem();
        if pem.tf == Some(Tf::Bool(true)) {
            pem.tf = None;
        }
        pem
    }
}

/// One disjunct of TLC's normal form, its conjuncts sorted as `Liveness.classifyExpr` sorts
/// them (`OSExprPem`): the bodies of its `<>[]`, `[]<>` over states and `[]<>` over actions,
/// and its tableau formula
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct Pem {
    pub ea_action: Vec<Tf>,
    pub ae_state: Vec<Tf>,
    pub ae_action: Vec<Tf>,
    pub tf: Option<Tf>,
    pub origins: Vec<usize>,
}

fn conjoined(tfs: Vec<Tf>) -> Option<Tf> {
    let mut out = Vec::with_capacity(tfs.len());
    tfs.into_iter().for_each(|f| add_conj(&mut out, f));
    (!out.is_empty()).then(|| junction(out, Tf::And))
}

impl Pem {
    fn of(term: Tf) -> Pem {
        let parts = match term {
            Tf::And(xs) => xs,
            x => vec![x],
        };
        let mut pem = Pem::default();
        let mut tfs = Vec::new();
        for c in parts {
            if let Some(body) = ea_body(&c).filter(|b| b.non_temporal()) {
                pem.ea_action.push(body.clone());
            } else if let Some(body) = ae_body(&c).filter(|b| b.non_temporal()) {
                if body.has_step() {
                    pem.ae_action.push(body.clone());
                } else {
                    pem.ae_state.push(body.clone());
                }
            } else {
                tfs.push(c);
            }
        }
        pem.tf = conjoined(tfs);
        pem
    }

    pub fn is_empty(&self) -> bool {
        self.ea_action.is_empty() && self.ae_state.is_empty() && self.ae_action.is_empty()
    }

    /// The bodies in the order `processLiveness` adds them to a solution's bins
    pub fn actions(&self) -> impl Iterator<Item = &Tf> {
        self.ae_action.iter().chain(&self.ea_action)
    }

    #[cfg(feature = "frontend")]
    pub fn bodies(&self) -> impl Iterator<Item = &Tf> {
        self.actions().chain(&self.ae_state)
    }

    /// The conjuncts again, as one formula, each body through `body`
    #[cfg(feature = "frontend")]
    pub fn formula(&self, mut body: impl FnMut(&Tf) -> Tf) -> Tf {
        let mut parts: Vec<Tf> = self.tf.iter().cloned().map(Tf::simplified).collect();
        for b in self.ae_action.iter().chain(&self.ae_state) {
            parts.push(Tf::always(Tf::eventually(body(b))));
        }
        for b in &self.ea_action {
            parts.push(Tf::eventually(Tf::always(body(b))));
        }
        Tf::and(parts)
    }

    #[cfg(feature = "frontend")]
    pub fn map(&self, f: &impl Fn(&Tf) -> Tf) -> Pem {
        let all = |xs: &[Tf]| xs.iter().map(f).collect();
        Pem {
            ea_action: all(&self.ea_action),
            ae_state: all(&self.ae_state),
            ae_action: all(&self.ae_action),
            tf: self.tf.as_ref().map(f),
            origins: self.origins.clone(),
        }
    }

    fn and(&self, next: &Pem) -> Pem {
        let cat = |a: &[Tf], b: &[Tf]| [a, b].concat();
        Pem {
            ea_action: cat(&self.ea_action, &next.ea_action),
            ae_state: cat(&self.ae_state, &next.ae_state),
            ae_action: cat(&self.ae_action, &next.ae_action),
            tf: conjoined(self.tf.iter().chain(&next.tf).cloned().collect()),
            origins: [&self.origins[..], &next.origins[..]].concat(),
        }
    }
}

/// The disjuncts of `f` in TLC's order, none for FALSE
pub(crate) fn pems(f: &Owned, tick: &mut dyn FnMut() -> R<()>) -> R<Vec<Pem>> {
    let terms = match Dnf::of(f, tick)? {
        Dnf::Leaf(Tf::Bool(false), _) => Vec::new(),
        Dnf::Disj(ds) => ds,
        d => vec![d],
    };
    Ok(terms.into_iter().map(Dnf::into_pem).collect())
}

/// The index of the group of `tf` among `bins`, a new one where none has it
fn bin_of<T: Default>(
    bins: &mut Vec<(Option<Tf>, T)>,
    tf: &Option<Tf>,
    tick: &mut dyn FnMut() -> R<()>,
) -> R<usize> {
    for (j, (t, _)) in bins.iter().enumerate() {
        tick()?;
        if t == tf {
            return Ok(j);
        }
    }
    bins.push((tf.clone(), T::default()));
    Ok(bins.len() - 1)
}

/// The disjuncts grouped by equal tableau formula, each group where its first disjunct was
pub(crate) fn group(pems: Vec<Pem>, tick: &mut dyn FnMut() -> R<()>) -> R<Vec<Vec<Pem>>> {
    let mut bins: Vec<(Option<Tf>, Vec<Pem>)> = Vec::new();
    for pem in pems {
        let j = bin_of(&mut bins, &pem.tf, tick)?;
        bins[j].1.push(pem);
    }
    Ok(bins.into_iter().map(|(_, b)| b).collect())
}

/// [`group`] of the disjuncts of `f`, leaving out of a product past [`MAX_NODES`] disjuncts
/// those that add nothing to their group's bins, its first disjunct kept
pub(crate) fn groups(f: &Owned, tick: &mut dyn FnMut() -> R<()>) -> R<Vec<Vec<Pem>>> {
    let Owned::Conj(xs) = f else {
        return group(pems(f, tick)?, tick);
    };
    tick()?;
    let (nes, total) = Dnf::factors(xs, tick)?;
    if total <= MAX_NODES {
        let mut res = vec![Pem::default()];
        for d in nes {
            let choices: Vec<Pem> = d.choices().into_iter().map(Dnf::into_factor).collect();
            let mut next = Vec::with_capacity(res.len() * choices.len());
            for prefix in &res {
                for c in &choices {
                    tick()?;
                    next.push(prefix.and(c));
                }
            }
            res = next;
        }
        return group(res, tick);
    }
    let factors: Vec<Vec<Pem>> = nes
        .into_iter()
        .map(|d| d.choices().into_iter().map(Dnf::into_factor).collect())
        .collect();
    let mut walk = Pruned::new(factors, tick)?;
    walk.from(0, &Pem::default(), tick)?;
    Ok(walk.bins.into_iter().map(|(_, b)| b.kept).collect())
}

/// What the factors from one on can add
#[derive(Default)]
struct Suffix {
    tfs: Vec<Option<Tf>>,
    bodies: Vec<(bool, Tf)>,
}

#[derive(Default)]
struct Bin {
    kept: Vec<Pem>,
    bodies: std::collections::BTreeSet<(bool, Tf)>,
}

/// The bodies of `pem`, each with whether it goes to `checkState`
fn binned(pem: &Pem) -> impl Iterator<Item = (bool, Tf)> + '_ {
    (pem.actions().map(|b| (false, b.clone())))
        .chain(pem.ae_state.iter().map(|b| (true, b.clone())))
}

/// A walk of a conjunction's product in `LNConj.toDNF`'s order that skips the subtrees
/// adding nothing to any bin
struct Pruned {
    factors: Vec<Vec<Pem>>,
    suffix: Vec<Suffix>,
    bins: Vec<(Option<Tf>, Bin)>,
}

impl Pruned {
    fn new(factors: Vec<Vec<Pem>>, tick: &mut dyn FnMut() -> R<()>) -> R<Self> {
        let mut suffix = vec![Suffix {
            tfs: vec![None],
            bodies: Vec::new(),
        }];
        for choices in factors.iter().rev() {
            let rest = suffix.last().expect("a suffix");
            let mut own: Vec<Option<Tf>> = Vec::new();
            let mut bodies = rest.bodies.clone();
            for c in choices {
                tick()?;
                crate::tf::push_uniq(&mut own, c.tf.clone());
                for b in binned(c) {
                    crate::tf::push_uniq(&mut bodies, b);
                }
            }
            let mut tfs = Vec::new();
            for a in &own {
                for b in &rest.tfs {
                    tick()?;
                    let tf = conjoined(a.iter().chain(b).cloned().collect());
                    crate::tf::push_uniq(&mut tfs, tf);
                    if tfs.len() > MAX_NODES {
                        return Err(too_many());
                    }
                }
            }
            suffix.push(Suffix { tfs, bodies });
        }
        suffix.reverse();
        Ok(Pruned {
            factors,
            suffix,
            bins: Vec::new(),
        })
    }

    fn settled(&self, at: usize, prefix: &Pem) -> bool {
        let rest = &self.suffix[at];
        rest.tfs.iter().all(|tf| {
            let tf = conjoined(prefix.tf.iter().chain(tf).cloned().collect());
            self.bins.iter().any(|(t, bin)| {
                *t == tf
                    && binned(prefix).all(|b| bin.bodies.contains(&b))
                    && rest.bodies.iter().all(|b| bin.bodies.contains(b))
            })
        })
    }

    fn from(&mut self, at: usize, prefix: &Pem, tick: &mut dyn FnMut() -> R<()>) -> R<()> {
        tick()?;
        if at == self.factors.len() {
            let j = bin_of(&mut self.bins, &prefix.tf, tick)?;
            let bin = &mut self.bins[j].1;
            let before = bin.bodies.len();
            bin.bodies.extend(binned(prefix));
            if bin.kept.is_empty() || bin.bodies.len() > before {
                bin.kept.push(prefix.clone());
            }
            return Ok(());
        }
        if self.settled(at, prefix) {
            return Ok(());
        }
        for i in 0..self.factors[at].len() {
            let next = prefix.and(&self.factors[at][i]);
            self.from(at + 1, &next, tick)?;
        }
        Ok(())
    }
}

/// Whether TLC's normal form of `f` puts an action in a tableau (`classifyExpr`'s
/// `TLC_LIVE_WRONG_FORMULA_FORMAT`)
#[cfg(feature = "frontend")]
pub(crate) fn illegal_step(f: &Tf, tick: &mut dyn FnMut() -> R<()>) -> R<bool> {
    if !f.has_step() {
        return Ok(false);
    }
    Ok(pems(&Owned::of(f.clone(), NO_ORIGIN), tick)?
        .iter()
        .any(|p| p.tf.as_ref().is_some_and(Tf::has_step)))
}

/// The junction `f` as `LNConj.eval` and `LNDisj.eval` read it, without the constants
/// `LNDisj.toDNF` leaves in it: operands past a constant that decides are dropped, and the
/// constant it decides to is returned beside what is read first
pub(crate) fn reading(f: &Tf) -> (Option<Tf>, Option<bool>) {
    let (and, xs) = match f {
        Tf::Bool(b) => return (None, Some(*b)),
        Tf::And(xs) => (true, xs),
        Tf::Or(xs) => (false, xs),
        leaf => return (Some(leaf.clone()), None),
    };
    let join = |xs: Vec<Tf>| junction(xs, if and { Tf::And } else { Tf::Or });
    let mut out = Vec::with_capacity(xs.len());
    let mut decided = None;
    for x in xs {
        match reading(x) {
            (None, Some(b)) if b == and => {}
            (read, Some(b)) => {
                out.extend(read.map(|g| fixed(g, b)));
                if b != and {
                    decided = Some(b);
                    break;
                }
            }
            (read, _) => out.extend(read),
        }
    }
    match (out.is_empty(), decided) {
        (true, d) => (None, Some(d.unwrap_or(and))),
        (false, None) => (Some(join(out)), None),
        (false, Some(b)) => {
            let last = out.pop().expect("an operand");
            out.push(fixed(last, b));
            (Some(join(out)), Some(b))
        }
    }
}

/// `g` read and then always `b`
fn fixed(g: Tf, b: bool) -> Tf {
    let xs = vec![g.clone(), g.neg()];
    if b { Tf::Or(xs) } else { Tf::And(xs) }
}

/// The operands of the body `f` that `LNDisj.eval` reads before a constant decides it. Only
/// the operands `LNDisj.toDNF` joins can be constants
pub(crate) fn read_part(f: &Tf) -> Tf {
    let Tf::Or(xs) = f else { return f.clone() };
    let mut out = Vec::with_capacity(xs.len());
    for x in xs {
        match x {
            Tf::Bool(false) => {}
            Tf::Bool(true) => break,
            x => out.push(x.clone()),
        }
    }
    if out.is_empty() {
        Tf::Bool(true)
    } else {
        junction(out, Tf::Or)
    }
}

/// `OrderOfSolution.hasEmptyPEMAndBoxFreePromises` negated for the disjuncts of one solution
#[cfg(feature = "frontend")]
pub(crate) fn warns_on_stutter(pems: &[Pem]) -> bool {
    fn has_box(f: &Tf) -> bool {
        match f {
            Tf::Always(_) => true,
            Tf::Eventually(x) => has_box(x),
            Tf::And(xs) | Tf::Or(xs) => xs.iter().any(has_box),
            Tf::Bool(_) | Tf::State(..) | Tf::Step(..) => false,
        }
    }
    fn in_promise(f: &Tf) -> bool {
        match f {
            Tf::Eventually(x) => has_box(x),
            Tf::Always(x) => in_promise(x),
            Tf::And(xs) | Tf::Or(xs) => xs.iter().any(in_promise),
            Tf::Bool(_) | Tf::State(..) | Tf::Step(..) => false,
        }
    }
    pems.iter().any(|p| !p.is_empty()) || pems.iter().any(|p| p.tf.as_ref().is_some_and(in_promise))
}

/// `Liveness.parseLiveness`: the SPECIFICATION's conjuncts `spec` and the negation of the
/// checks, given negated
pub(crate) fn livespec(mut spec: Vec<Owned>, checks: Vec<Owned>) -> Owned {
    if checks.is_empty() {
        return Owned::Leaf(Tf::Bool(false), NO_ORIGIN);
    }
    let checks = Owned::join(checks, false);
    if let Owned::Leaf(Tf::Bool(true), o) = checks {
        return match Owned::join(spec, true) {
            Owned::Leaf(Tf::Bool(true), _) => Owned::Leaf(Tf::Bool(true), o),
            spec => Owned::Conj(vec![spec, Owned::Leaf(Tf::Bool(true), o)]),
        };
    }
    spec.push(checks);
    Owned::join(spec, true)
}

/// The tableau formula `f` with the constants `LNDisj.toDNF` left in its state-level
/// junctions taken out as [`reading`] takes them
pub(crate) fn readable(f: &Tf) -> Tf {
    match f {
        Tf::And(_) | Tf::Or(_) if f.non_temporal() => match reading(f) {
            (Some(read), _) => read,
            (None, b) => Tf::Bool(b == Some(true)),
        },
        Tf::And(xs) => Tf::And(xs.iter().map(readable).collect()),
        Tf::Or(xs) => Tf::Or(xs.iter().map(readable).collect()),
        Tf::Always(x) => Tf::Always(Box::new(readable(x))),
        Tf::Eventually(x) => Tf::Eventually(Box::new(readable(x))),
        leaf => leaf.clone(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn ae(f: Tf) -> Tf {
        Tf::always(Tf::eventually(f))
    }

    fn ea(f: Tf) -> Tf {
        Tf::eventually(Tf::always(f))
    }

    fn s(k: usize) -> Tf {
        Tf::State(k, true)
    }

    fn terms(f: Tf) -> Vec<Pem> {
        pems(&Owned::of(f, 0), &mut || Ok(())).unwrap()
    }

    #[test]
    fn a_disjunction_joins_its_eventualities_into_its_last_disjunct() {
        let got = terms(Tf::or(vec![
            ae(s(2)),
            ea(s(0)),
            ae(Tf::Step(0, true)),
            ae(s(1)),
        ]));
        assert_eq!(got.len(), 2);
        assert_eq!(got[0].ea_action, [s(0)]);
        assert_eq!(
            got[1].ae_action,
            [Tf::Or(vec![s(2), Tf::Step(0, true), s(1)])]
        );
    }

    #[test]
    fn a_conjunction_varies_its_first_operand_slowest() {
        let pair = |a, b| Tf::or(vec![ea(s(a)), ea(s(b))]);
        let got: Vec<_> = terms(Tf::and(vec![pair(0, 1), pair(2, 3)]))
            .into_iter()
            .map(|p| p.ea_action)
            .collect();
        assert_eq!(
            got,
            [[s(0), s(2)], [s(0), s(3)], [s(1), s(2)], [s(1), s(3)]]
        );
    }

    #[test]
    fn a_lone_eventuality_inside_a_conjunction_stays_apart() {
        // a conjunction of one disjunct keeps its operand wrapped in an LNDisj
        let inner = Tf::and(vec![Tf::or(vec![ae(s(0)), ae(s(1))]), ea(s(2))]);
        let got = terms(Tf::or(vec![inner, ae(s(3))]));
        assert_eq!(got.len(), 2);
        assert_eq!(got[0].ae_state, [Tf::Or(vec![s(0), s(1)])]);
        assert_eq!(got[0].ea_action, [s(2)]);
        assert_eq!(got[1].ae_state, [s(3)]);
    }

    #[test]
    fn disjuncts_with_one_tableau_share_the_first_ones_group() {
        let t = Tf::always(s(9));
        let f = Tf::or(vec![
            Tf::and(vec![t.clone(), ea(s(0))]),
            ea(s(1)),
            Tf::and(vec![t.clone(), ea(s(2))]),
        ]);
        let got = group(terms(f), &mut || Ok(())).unwrap();
        assert_eq!(got.len(), 2);
        assert_eq!(got[0][1].ea_action, [s(2)]);
        assert_eq!(got[1][0].ea_action, [s(1)]);
    }

    #[test]
    fn constants_cut_what_a_joined_body_reads() {
        let got = terms(Tf::or(vec![
            ae(Tf::Bool(false)),
            ae(s(0)),
            ae(Tf::Bool(true)),
            ae(s(1)),
        ]));
        assert_eq!(read_part(&got[0].ae_state[0]), s(0));
    }

    #[test]
    fn a_product_past_the_limit_keeps_the_bins_in_order() {
        let spec = (0..16).map(|k| Owned::of(Tf::fairness(true, k, k), NO_ORIGIN));
        let f = livespec(spec.collect(), vec![Owned::of(ea(s(99)), 0)]);
        assert_eq!(pems(&f, &mut || Ok(())), Err(too_many()));
        let got = groups(&f, &mut || Ok(())).unwrap();
        assert_eq!(got.len(), 1);
        let mut first = Vec::new();
        for p in &got[0] {
            for b in p.actions() {
                crate::tf::push_uniq(&mut first, b.clone());
            }
        }
        let mut want: Vec<Tf> = (0..16).map(|k| Tf::State(k, false)).collect();
        want.push(s(99));
        want.extend((0..16).rev().map(|k| Tf::Step(k, true)));
        assert_eq!(first, want);
    }
}
