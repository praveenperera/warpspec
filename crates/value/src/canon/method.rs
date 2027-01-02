//! The library operators TLC computes in Java from whole values, with no operator
//! argument to call back
//!
//! Each runs on any [`Build`] store, so a constant call and a run's arena share one
//! definition. The checks a method makes of its operands before it computes are not here: the
//! callers read them from the one table of Java calls (`warpspec_sema::overrides::call`)

use super::ops::{OpErr, as_int_in, mem, mismatch, record, seq, seq_elems_as, set, set_members};
use super::{
    Build, CheckError, ComparablePair, Decline, Node, OpErrorClass, OpFault, Store, to_tlc_string,
};
use crate::error::{Refusal, ResourceStop};

/// Most members of a set [`ValueMethod::SetToSeqs`] lists the orders of
const MAX_ORDERED: usize = 8;

/// A Java method of one value
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ValueMethod {
    /// `SequencesExt!SetToSeqs`, every order of a set's members
    SetToSeqs,
    /// `SequencesExt!LongestCommonPrefix` of a nonempty set of sequences or strings
    LongestCommonPrefix,
    /// `DyadicRationals!Reduce` of a record of integers `num` and `den`
    DyadicReduce,
    /// `UndirectedGraphs!ConnectedComponents` of a graph record
    ConnectedComponents,
    /// `Graphs!IsStronglyConnected` of a graph record
    StronglyConnected,
    /// `TLC!ToString` of a scalar. TLC writes a compound value by how it holds it, which no
    /// [`Build`] store tells
    ToString,
    /// Membership in `STRING`, which fails on a value that is no string and no model value
    InStrings,
}

impl ValueMethod {
    /// Every method, at its [`Self::index`]
    pub const ALL: [Self; 7] = [
        Self::SetToSeqs,
        Self::LongestCommonPrefix,
        Self::DyadicReduce,
        Self::ConnectedComponents,
        Self::StronglyConnected,
        Self::ToString,
        Self::InStrings,
    ];

    /// Its place in [`Self::ALL`], which compiled code names it by
    pub const fn index(self) -> u32 {
        self as u32
    }

    /// The method compiled code names `index`
    pub fn from_index(index: u32) -> Option<Self> {
        Self::ALL.get(usize::try_from(index).ok()?).copied()
    }

    /// The class of the errors it raises on operands that pass its checks. [`Self::run`]
    /// declines where TLC raises one of another class
    pub const fn error_class(self) -> OpErrorClass {
        match self {
            Self::LongestCommonPrefix | Self::InStrings => OpErrorClass::Module,
            Self::SetToSeqs
            | Self::DyadicReduce
            | Self::ConnectedComponents
            | Self::StronglyConnected
            | Self::ToString => OpErrorClass::Core,
        }
    }

    /// Its value on `v`
    pub fn run<'s, S: Build + ?Sized, E: OpErr>(
        self,
        s: &'s S,
        v: S::Ref<'s>,
    ) -> Result<S::Child, E> {
        let result = match self {
            Self::SetToSeqs => orders(s, v),
            Self::LongestCommonPrefix => common_prefix(s, v),
            Self::DyadicReduce => reduce(s, v),
            Self::ConnectedComponents => components(s, v),
            Self::StronglyConnected => strongly_connected(s, v),
            Self::ToString => scalar_text(s, v),
            Self::InStrings => in_strings(s, v),
        };
        result.map_err(|e| match e {
            Raised::Tlc(f) if f.error_class() != self.error_class() => {
                refused(format!("{self:?}, whose Java failed in its own words: {f}")).into()
            }
            Raised::Tlc(f) => f.into(),
            Raised::Decline(d) => d.into(),
            Raised::Stop(stop) => stop.into(),
        })
    }
}

/// An error before [`ValueMethod::run`] has checked its class
enum Raised {
    Tlc(OpFault),
    Decline(Decline),
    Stop(ResourceStop),
}

impl From<OpFault> for Raised {
    fn from(f: OpFault) -> Self {
        Self::Tlc(f)
    }
}

impl From<Decline> for Raised {
    fn from(d: Decline) -> Self {
        Self::Decline(d)
    }
}

impl From<ResourceStop> for Raised {
    fn from(stop: ResourceStop) -> Self {
        Self::Stop(stop)
    }
}

impl From<CheckError> for Raised {
    fn from(e: CheckError) -> Self {
        match e {
            CheckError::Tlc(f) => Self::Tlc(f),
            CheckError::Decline(d) => Self::Decline(d),
        }
    }
}

type Made<'s, S> = Result<<S as super::Read>::Child, Raised>;

fn refused(why: String) -> Decline {
    Decline::Refused(Refusal::Unsupported(why))
}

/// The text TLC writes the scalar `v` as
fn scalar_text<'s, S: Build + ?Sized>(s: &'s S, v: S::Ref<'s>) -> Made<'s, S> {
    match s.node(v) {
        Node::Bool(_) | Node::Int(_) | Node::Model(_) | Node::Str(_) => {
            Ok(s.make_str(&to_tlc_string(s, v))?)
        }
        Node::Set(_) | Node::Seq(_) | Node::Rec(_) | Node::Fun(_) => {
            Err(refused("ToString of a value TLC may hold in several forms".into()).into())
        }
    }
}

fn in_strings<'s, S: Build + ?Sized>(s: &'s S, v: S::Ref<'s>) -> Made<'s, S> {
    match s.node(v) {
        Node::Str(_) => Ok(s.make_bool(true)?),
        Node::Model(m) if s.model_type(m).is_none() => Ok(s.make_bool(false)?),
        Node::Model(_) => Err(refused("a typed model value tested for STRING".into()).into()),
        Node::Bool(_)
        | Node::Int(_)
        | Node::Set(_)
        | Node::Seq(_)
        | Node::Rec(_)
        | Node::Fun(_) => {
            Err(mismatch(s, OpErrorClass::Module, "\\in STRING", "a string", v).into())
        }
    }
}

/// Every order of the members of the set `v`, the orders of `{}` being `<<>>` alone
fn orders<'s, S: Build + ?Sized>(s: &'s S, v: S::Ref<'s>) -> Made<'s, S> {
    let xs = set_members(s, v, "SetToSeqs")?;
    if xs.len() > MAX_ORDERED {
        return Err(ResourceStop::TooLarge {
            what: "the orders of a set",
            size: xs.len() as u64,
        }
        .into());
    }
    let mut rows: Vec<Vec<S::Child>> = vec![Vec::new()];
    for x in xs {
        rows = rows
            .iter()
            .flat_map(|row| {
                (0..=row.len()).map(move |at| {
                    let mut row = row.clone();
                    row.insert(at, x.clone());
                    row
                })
            })
            .collect();
    }
    let rows = rows.into_iter().map(|row| seq::<_, Raised>(s, row));
    let rows = rows.collect::<Result<Vec<_>, _>>()?;
    set(s, rows)
}

fn common_prefix<'s, S: Build + ?Sized>(s: &'s S, v: S::Ref<'s>) -> Made<'s, S> {
    let op = "LongestCommonPrefix";
    let xs = set_members(s, v, op)?;
    let Some((first, rest)) = xs.split_first() else {
        return Err(OpFault::EmptySeq { op }.into());
    };
    if let Node::Str(text) = s.node(s.child(first)) {
        return common_text(s, s.str_text(text), rest);
    }
    let elems = |x: &'s S::Child| seq_elems_as(s, s.child(x), op, OpErrorClass::Module);
    let first = elems(first)?;
    // the shortest sequence sorts first, so no other ends before it
    let mut most = first.len();
    for x in rest {
        for (i, (a, b)) in first.iter().zip(elems(x)?).take(most).enumerate() {
            if !ComparablePair::new(s, op, s.child(a), s.child(b))?.eq() {
                most = i;
                break;
            }
        }
        // the Java returns before it reads what follows
        if most == 0 {
            break;
        }
    }
    seq(s, first[..most].to_vec())
}

/// The longest prefix of `first`, in Java's UTF-16 units, that every string of `rest` has
fn common_text<'s, S: Build + ?Sized>(s: &'s S, first: &str, rest: &'s [S::Child]) -> Made<'s, S> {
    let mut prefix: Vec<u16> = first.encode_utf16().collect();
    for x in rest {
        if prefix.is_empty() {
            break;
        }
        let Node::Str(other) = s.node(s.child(x)) else {
            return Err(refused("a prefix of strings and other values".into()).into());
        };
        let mut units = s.str_text(other).encode_utf16();
        for i in 0..prefix.len() {
            match units.next() {
                Some(unit) if unit == prefix[i] => {}
                Some(_) => {
                    prefix.truncate(i);
                    break;
                }
                None => {
                    return Err(refused(
                        "a prefix whose Java reads past a string TLC interned later".into(),
                    )
                    .into());
                }
            }
        }
    }
    let text = String::from_utf16(&prefix)
        .map_err(|_| refused("a prefix that ends within a surrogate pair".into()))?;
    Ok(s.make_str(&text)?)
}

/// The field `name` of the record `v`, with the field's own name to build another record of
fn field<'s, S: Store + ?Sized>(
    s: &'s S,
    v: S::Ref<'s>,
    name: &str,
) -> Option<&'s (S::Str, S::Child)> {
    match s.node(v) {
        Node::Rec(fs) => fs.iter().find(|(n, _)| s.str_text(n) == name),
        _ => None,
    }
}

/// `p` in lowest terms, which is `p` itself, with whatever other fields it has, where
/// it already is
fn reduce<'s, S: Build + ?Sized>(s: &'s S, p: S::Ref<'s>) -> Made<'s, S> {
    let part = |name: &str| {
        let (key, x) = field(s, p, name).ok_or_else(|| OpFault::NotInDomain {
            arg: format!("\"{name}\""),
            func: to_tlc_string(s, p),
        })?;
        let n = as_int_in(s, s.child(x), "Reduce", OpErrorClass::Core)?;
        Ok::<_, Raised>((key.clone(), n))
    };
    let (den, num) = (part("den")?, part("num")?);
    let (mut a, mut b) = (den.1.unsigned_abs(), num.1.unsigned_abs());
    while b != 0 {
        (a, b) = (b, a % b);
    }
    if a == 1 {
        return Ok(s.own(p));
    }
    if a == 0 {
        return Err(OpFault::Thrown {
            op: "Reduce",
            message: "/ by zero",
        }
        .into());
    }
    // a divisor of 2^31, which no Java int holds
    let gcd = i32::try_from(a).map_err(|_| {
        refused(format!(
            "Reduce of {}, whose Java divides by {a}",
            to_tlc_string(s, p)
        ))
    })?;
    let fields = vec![
        (den.0, s.make_int(den.1 / gcd)?),
        (num.0, s.make_int(num.1 / gcd)?),
    ];
    record(s, fields)
}

/// The nodes and edges of a graph record, sets both where the operand passed its checks
type Graph<'s, S> = (&'s [<S as super::Read>::Child], Vec<(usize, usize)>);

/// The nodes of the graph `g`, and the edges between two of them that `ends` reads, by
/// position. The Java skips an edge `ends` has no answer on, and one that leaves the graph
fn graph<'s, S: Store + ?Sized>(
    s: &'s S,
    g: S::Ref<'s>,
    ends: impl Fn(S::Ref<'s>) -> Option<[S::Ref<'s>; 2]>,
) -> Result<Graph<'s, S>, Raised> {
    let members = |name: &str| {
        let x = field(s, g, name).and_then(|(_, x)| match s.node(s.child(x)) {
            Node::Set(xs) => Some((s.child(x), xs)),
            _ => None,
        });
        x.ok_or_else(|| refused(format!("a graph without a set of {name}s")))
    };
    let (set, nodes) = members("node")?;
    let (_, edges) = members("edge")?;
    let mut links = Vec::new();
    for e in edges {
        let Some([from, to]) = ends(s.child(e)) else {
            continue;
        };
        if !mem::<_, Raised>(s, from, set)? || !mem::<_, Raised>(s, to, set)? {
            continue;
        }
        let at = |x| {
            nodes
                .iter()
                .position(|n| s.identical(s.child(n), x))
                .expect("a member of the set")
        };
        links.push((at(from), at(to)));
    }
    Ok((nodes, links))
}

/// The sets of nodes joined by edges, an edge being a set of one or two
fn components<'s, S: Build + ?Sized>(s: &'s S, g: S::Ref<'s>) -> Made<'s, S> {
    let (nodes, links) = graph(s, g, |e| match s.node(e) {
        Node::Set([a]) => Some([s.child(a), s.child(a)]),
        Node::Set([a, b]) => Some([s.child(a), s.child(b)]),
        _ => None,
    })?;
    let mut of: Vec<usize> = (0..nodes.len()).collect();
    for (a, b) in links {
        let (keep, drop) = (of[a], of[b]);
        for at in &mut of {
            if *at == drop {
                *at = keep;
            }
        }
    }
    let mut out = Vec::new();
    for root in 0..nodes.len() {
        let part: Vec<S::Child> = (nodes.iter().zip(&of))
            .filter(|(_, at)| **at == root)
            .map(|(x, _)| x.clone())
            .collect();
        if !part.is_empty() {
            out.push(set::<_, Raised>(s, part)?);
        }
    }
    set(s, out)
}

/// Whether the first node reaches every node, and every node reaches it, along edges that are
/// pairs
fn strongly_connected<'s, S: Build + ?Sized>(s: &'s S, g: S::Ref<'s>) -> Made<'s, S> {
    let (nodes, links) = graph(s, g, |e| match s.node(e) {
        Node::Seq([a, b]) => Some([s.child(a), s.child(b)]),
        _ => None,
    })?;
    let all_reached = |forward: bool| {
        let mut reached = vec![false; nodes.len()];
        let mut next = vec![0];
        reached[0] = true;
        while let Some(at) = next.pop() {
            for &(a, b) in &links {
                let (from, to) = if forward { (a, b) } else { (b, a) };
                if from == at && !reached[to] {
                    reached[to] = true;
                    next.push(to);
                }
            }
        }
        reached.into_iter().all(|r| r)
    };
    Ok(s.make_bool(nodes.is_empty() || (all_reached(true) && all_reached(false)))?)
}
