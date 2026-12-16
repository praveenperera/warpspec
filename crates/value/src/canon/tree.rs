//! Owned canonical values, and the one boundary from TLC's object model into them
//!
//! [`Value::to_canon`] turns a [`Value`] into a [`CanonValue`] exactly when nothing TLC's Java
//! heap keeps beside the value can change what TLC does with it: converting the canonical
//! value back ([`CanonValue::to_value`]) gives a value of the same runtime identity, with a
//! function's key layout marked checked, as the walk compared its keys in TLC's order. It refuses
//! ([`IdentitySensitive`]) a set TLC keeps unlisted or a function it keeps unbuilt, entries
//! whose order TLC has yet to normalize, a set or function domain whose members TLC's order
//! could fail to compare, and a Java class other than the one the canonical value converts
//! back to (a function on an interval, a record built as a function)

use std::cmp::Ordering;
use std::collections::HashMap;
use std::fmt;
use std::rc::Rc;

use super::{Build, Node, OpFault, ResourceStop, Store, cmp, eq, sort_set, write_tlc};
use crate::error::{Failure, Fault, NoAnswer, Refusal, TlcError};
use crate::{Atom, Budget, Dom, Interner, Items, Normalization, RecordForm, RuntimeClass, Value};

/// A canonical value that owns its parts, sharing them between clones: the form the compiler
/// sees a constant in. Its names are the [`Atom`]s of TLC's string table, which order strings
/// and model values as TLC does
///
/// `==` and hashing are of the values themselves, since each has one form. TLC's own order and
/// equality, which fail on values TLC cannot compare, are [`CanonValue::tlc_cmp`] and
/// [`CanonValue::tlc_eq`], and `Display` prints the value as TLC does
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum CanonValue {
    Bool(bool),
    Int(i32),
    Str(Atom),
    Model(Atom),
    /// Members sorted in TLC's order, without duplicates
    Set(Rc<[CanonValue]>),
    /// A sequence or tuple: the function on `1..n`, the empty function included
    Seq(Rc<[CanonValue]>),
    /// A function on a nonempty set of strings, sorted by field name in TLC's order
    Rec(Rc<[(Atom, CanonValue)]>),
    /// Any other function, sorted by key in TLC's order
    Fun(Rc<[(CanonValue, CanonValue)]>),
}

/// The [`Store`] of owned [`CanonValue`]s. It reads values with no names ([`Tree::READ`]);
/// to build values with TLC's operators it holds the interner (`Tree(&interner)`), as a
/// string made at run time takes the next place in TLC's table of names
#[derive(Clone, Copy, Debug, Default)]
pub struct Tree<N = NoNames>(pub N);

/// What a [`Tree`] that only reads values holds: no names, so it makes no new string
#[derive(Clone, Copy, Debug, Default)]
pub struct NoNames;

impl Tree {
    /// The store that reads owned values
    pub const READ: Tree = Tree(NoNames);
}

impl<N> Store for Tree<N> {
    type Ref<'s>
        = &'s CanonValue
    where
        Self: 's;
    type Child = CanonValue;
    type Str = Atom;
    type Model = Atom;

    fn node<'s>(&'s self, v: &'s CanonValue) -> Node<'s, Self> {
        match v {
            CanonValue::Bool(b) => Node::Bool(*b),
            CanonValue::Int(i) => Node::Int(*i),
            CanonValue::Str(s) => Node::Str(s),
            CanonValue::Model(m) => Node::Model(m),
            CanonValue::Set(xs) => Node::Set(xs),
            CanonValue::Seq(xs) => Node::Seq(xs),
            CanonValue::Rec(fs) => Node::Rec(fs),
            CanonValue::Fun(kv) => Node::Fun(kv),
        }
    }

    fn child<'s>(&'s self, c: &'s CanonValue) -> &'s CanonValue {
        c
    }

    fn shorten<'a: 'b, 'b>(v: &'a CanonValue) -> &'b CanonValue
    where
        Self: 'a,
    {
        v
    }

    fn same<'s>(&'s self, a: &'s CanonValue, b: &'s CanonValue) -> bool {
        match (a, b) {
            (CanonValue::Bool(x), CanonValue::Bool(y)) => x == y,
            (CanonValue::Int(x), CanonValue::Int(y)) => x == y,
            (CanonValue::Str(x), CanonValue::Str(y))
            | (CanonValue::Model(x), CanonValue::Model(y)) => x == y,
            (CanonValue::Set(x), CanonValue::Set(y)) | (CanonValue::Seq(x), CanonValue::Seq(y)) => {
                Rc::ptr_eq(x, y)
            }
            (CanonValue::Rec(x), CanonValue::Rec(y)) => Rc::ptr_eq(x, y),
            (CanonValue::Fun(x), CanonValue::Fun(y)) => Rc::ptr_eq(x, y),
            _ => false,
        }
    }

    fn identical<'s>(&'s self, a: &'s CanonValue, b: &'s CanonValue) -> bool {
        a == b
    }

    fn str_text<'s>(&'s self, s: &'s Atom) -> &'s str {
        s.as_str()
    }

    fn model_name<'s>(&'s self, m: &'s Atom) -> &'s str {
        m.as_str()
    }

    fn str_cmp(&self, a: &Atom, b: &Atom) -> Ordering {
        a.cmp(b)
    }

    fn model_cmp(&self, a: &Atom, b: &Atom) -> Ordering {
        a.cmp(b)
    }

    fn model_type(&self, m: &Atom) -> Option<char> {
        m.model_type()
    }
}

impl Build for Tree<&Interner> {
    fn own<'s>(&'s self, v: &'s CanonValue) -> CanonValue {
        v.clone()
    }

    fn make_bool(&self, b: bool) -> Result<CanonValue, ResourceStop> {
        Ok(CanonValue::Bool(b))
    }

    fn make_int(&self, i: i32) -> Result<CanonValue, ResourceStop> {
        Ok(CanonValue::Int(i))
    }

    fn make_str(&self, text: &str) -> Result<CanonValue, ResourceStop> {
        Ok(CanonValue::Str(self.0.atom(text)))
    }

    fn make_field(&self, s: &Atom) -> Result<CanonValue, ResourceStop> {
        Ok(CanonValue::Str(s.clone()))
    }

    fn make_set(&self, xs: &[CanonValue]) -> Result<CanonValue, ResourceStop> {
        Ok(CanonValue::Set(xs.into()))
    }

    fn make_seq(&self, xs: &[CanonValue]) -> Result<CanonValue, ResourceStop> {
        Ok(CanonValue::Seq(xs.into()))
    }

    fn make_rec(&self, fs: &[(Atom, CanonValue)]) -> Result<CanonValue, ResourceStop> {
        Ok(CanonValue::Rec(fs.into()))
    }

    fn make_fun(&self, kv: &[(CanonValue, CanonValue)]) -> Result<CanonValue, ResourceStop> {
        Ok(CanonValue::Fun(kv.into()))
    }
}

impl CanonValue {
    /// The value as a node of the [`Tree`] store
    pub fn node(&self) -> Node<'_, Tree> {
        Tree::READ.node(self)
    }

    /// TLC's order on two values (`compareTo`), an error where TLC cannot compare them
    pub fn tlc_cmp(&self, other: &CanonValue) -> Result<Ordering, OpFault> {
        cmp(&Tree::READ, self, other)
    }

    /// TLC's equality (`=`), an error where TLC cannot compare the values
    pub fn tlc_eq(&self, other: &CanonValue) -> Result<bool, OpFault> {
        eq(&Tree::READ, self, other)
    }

    /// The value in TLC's object model, as the evaluator builds it: a set enumeration, a
    /// tuple, a record and a function on its listed keys
    pub fn to_value(&self) -> Value {
        // nothing is admitted against a memory gate outside evaluation, so only a failed
        // allocation can stop it, as with any other allocation
        const B: Budget<'static> = Budget::OUTSIDE_EVAL;
        fn items<T>(xs: Vec<T>) -> Items<T> {
            B.items(xs)
                .expect("allocating the entries of a canonical value's object")
        }
        match self {
            CanonValue::Bool(b) => Value::Bool(*b),
            CanonValue::Int(i) => Value::Int(i64::from(*i)),
            CanonValue::Str(s) => Value::Str(s.clone()),
            CanonValue::Model(m) => Value::Model(m.clone()),
            CanonValue::Set(xs) => {
                Value::set_sorted(items(xs.iter().map(Self::to_value).collect()))
            }
            CanonValue::Seq(xs) => Value::tuple(items(xs.iter().map(Self::to_value).collect())),
            CanonValue::Rec(fs) => Value::Rec(
                items(fs.iter().map(|(n, x)| (n.clone(), x.to_value())).collect()),
                RecordForm::Record,
            ),
            // the keys are in the order TLC's comparisons gave them, which `to_canon` checked
            CanonValue::Fun(kv) => Value::Fun(
                Items::normalized_domain(
                    kv.iter()
                        .map(|(k, x)| (k.to_value(), x.to_value()))
                        .collect(),
                    B,
                )
                .expect("allocating the entries of a canonical value's object"),
                Dom::Listed,
            ),
        }
    }
}

impl fmt::Display for CanonValue {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write_tlc(&Tree::READ, self, f)
    }
}

/// What about a value makes its behavior depend on more than its canonical form
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum IdentitySensitive {
    /// A set TLC keeps unlisted, or a function it keeps unbuilt (`FcnLambdaValue`): listing
    /// or building it is TLC's to do, with its errors, only when it must
    Lazy(RuntimeClass),
    /// Entries in the order they were built, which TLC normalizes only when something needs
    /// it, or whose normalization raised an error TLC holds until then
    InsertionOrder,
    /// Members of a set, or keys of a function, that TLC's order cannot compare pairwise, so
    /// whether normalizing them fails depends on which pairs TLC happens to compare
    MixedKinds,
    /// A Java class other than the one the canonical value converts back to, such as a
    /// function built on an interval or a record built as a function, which TLC prints or
    /// reports errors for differently
    Class(RuntimeClass),
}

impl fmt::Display for IdentitySensitive {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Lazy(class) => write!(f, "TLC keeps this value unlisted or unbuilt ({class:?})"),
            Self::InsertionOrder => f.write_str("TLC has yet to normalize this value's order"),
            Self::MixedKinds => {
                f.write_str("TLC's order cannot compare every pair of this value's members")
            }
            Self::Class(class) => write!(
                f,
                "TLC holds this value as a {class:?}, which its canonical form does not keep"
            ),
        }
    }
}

/// Why [`Value::to_canon`] gave no canonical value
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum CanonError {
    /// The value's behavior depends on TLC's heap history, so no canonical value stands for
    /// it: the reference evaluator must handle it
    IdentitySensitive(IdentitySensitive),
    /// TLC raises this error too, as the value is walked
    Tlc(TlcError),
    /// The walk was refused or stopped, such as by the time limit or the memory gate
    NoAnswer(NoAnswer),
}

impl fmt::Display for CanonError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::IdentitySensitive(why) => why.fmt(f),
            Self::Tlc(e) => e.fmt(f),
            Self::NoAnswer(n) => n.fmt(f),
        }
    }
}

impl std::error::Error for CanonError {}

impl From<IdentitySensitive> for CanonError {
    fn from(why: IdentitySensitive) -> Self {
        Self::IdentitySensitive(why)
    }
}

impl From<Fault> for CanonError {
    fn from(f: Fault) -> Self {
        match f.split() {
            Failure::Tlc(e) => Self::Tlc(e),
            Failure::Refusal(r) => Self::NoAnswer(NoAnswer::Refusal(r)),
            Failure::Stop(s) => Self::NoAnswer(NoAnswer::Stop(s)),
        }
    }
}

impl Value {
    /// The canonical value this value is, or why there is none (see [`IdentitySensitive`]).
    /// The one boundary from TLC's object model into canonical values: what it gives converts
    /// back ([`CanonValue::to_value`]) to a value of this one's runtime identity (see the module
    /// documentation for a function's key layout)
    pub fn to_canon(&self, b: Budget<'_>) -> Result<CanonValue, CanonError> {
        Ok(canon(self, b)?.0)
    }
}

/// A value's deep kind, for whether TLC's order can compare two values: two values whose
/// shapes join compare without error (see [`Shape::join`])
#[derive(Clone, Debug)]
enum Shape {
    /// No constraint: only untyped model values, which compare with every value
    Any,
    Bool,
    Int,
    Str,
    /// A model value typed by this letter, which compares only with model values of its type
    /// or untyped ones
    Model(char),
    /// A set of members of this shape
    Set(Box<Shape>),
    /// A function: sequences, records and other functions all compare as functions
    Fcn(Box<FcnShape>),
}

/// The shape of the functions in a collection, kept apart where TLC never compares them
#[derive(Clone, Debug, Default)]
struct FcnShape {
    /// By domain size, the shape of each position's key: functions of one size compare key
    /// by key
    keys: HashMap<usize, Vec<Shape>>,
    /// By length, each position's element: sequences of one length compare element by element
    seqs: HashMap<usize, Vec<Shape>>,
    /// By field names, each field's value: only records on one domain compare values
    recs: HashMap<Vec<Atom>, Vec<Shape>>,
    /// By domain size, each position's value: other functions of one size may compare values
    funs: HashMap<usize, Vec<Shape>>,
}

impl Shape {
    /// The shape of values of both shapes, or `None` when TLC's order may fail comparing one
    /// value of each. Joining is conservative: it joins parts TLC compares only when earlier
    /// parts are equal, such as the values of two functions of one size
    fn join(self, other: &Shape) -> Option<Shape> {
        Some(match (self, other) {
            (Shape::Any, b) => b.clone(),
            (a, Shape::Any) => a,
            (Shape::Bool, Shape::Bool) => Shape::Bool,
            (Shape::Int, Shape::Int) => Shape::Int,
            (Shape::Str, Shape::Str) => Shape::Str,
            (Shape::Model(x), Shape::Model(y)) if x == *y => Shape::Model(x),
            (Shape::Set(a), Shape::Set(b)) => Shape::Set(Box::new(a.join(b)?)),
            (Shape::Fcn(mut a), Shape::Fcn(b)) => {
                join_maps(&mut a.keys, &b.keys)?;
                join_maps(&mut a.seqs, &b.seqs)?;
                join_maps(&mut a.recs, &b.recs)?;
                join_maps(&mut a.funs, &b.funs)?;
                Shape::Fcn(a)
            }
            _ => return None,
        })
    }
}

/// Joins `b`'s positional shapes into `a`'s, position by position under each key
fn join_maps<K: Clone + Eq + std::hash::Hash>(
    a: &mut HashMap<K, Vec<Shape>>,
    b: &HashMap<K, Vec<Shape>>,
) -> Option<()> {
    for (k, ys) in b {
        match a.get_mut(k) {
            Some(xs) => {
                for (x, y) in xs.iter_mut().zip(ys) {
                    *x = std::mem::replace(x, Shape::Any).join(y)?;
                }
            }
            None => {
                a.insert(k.clone(), ys.clone());
            }
        }
    }
    Some(())
}

/// The join of `shapes`, or a refusal when two of them may fail to compare
fn join_all<'a>(shapes: impl IntoIterator<Item = &'a Shape>) -> Result<Shape, IdentitySensitive> {
    let mut acc = Shape::Any;
    for s in shapes {
        acc = acc.join(s).ok_or(IdentitySensitive::MixedKinds)?;
    }
    Ok(acc)
}

/// Admits `n` entries of `T` for a canonical value being built
fn admit<T>(b: Budget<'_>, n: usize) -> Result<(), CanonError> {
    b.tick()?;
    b.admit_items::<T>(n)?;
    Ok(())
}

/// The canonical value of `v` and its shape
fn canon(v: &Value, b: Budget<'_>) -> Result<(CanonValue, Shape), CanonError> {
    let class = v.runtime_class();
    match v.normalization() {
        // an unsorted enumeration is as much an insertion order as a record's fields
        Normalization::Insertion => return Err(IdentitySensitive::InsertionOrder.into()),
        Normalization::Lazy => return Err(IdentitySensitive::Lazy(class).into()),
        Normalization::Normalized => {}
    }
    if matches!(v, Value::Lazy(_) | Value::LazyFun(_)) || class == RuntimeClass::FcnLambda {
        return Err(IdentitySensitive::Lazy(class).into());
    }
    let wrong_class = || CanonError::from(IdentitySensitive::Class(class));
    Ok(match v {
        Value::Bool(x) => (CanonValue::Bool(*x), Shape::Bool),
        Value::Int(i) => match i32::try_from(*i) {
            Ok(i) => (CanonValue::Int(i), Shape::Int),
            Err(_) => {
                return Err(CanonError::NoAnswer(NoAnswer::Refusal(
                    Refusal::Unsupported(format!("{i} is outside TLC's 32-bit integers")),
                )));
            }
        },
        Value::Str(s) => (CanonValue::Str(s.clone()), Shape::Str),
        Value::Model(m) => {
            let shape = m.model_type().map_or(Shape::Any, Shape::Model);
            (CanonValue::Model(m.clone()), shape)
        }
        Value::Set(xs) => {
            admit::<CanonValue>(b, xs.len())?;
            let (mut members, shapes) = canon_all(xs.iter(), b)?;
            let shape = join_all(&shapes)?;
            // a caller may hold a set in storage order; with every pair comparable, TLC's
            // sort of it cannot fail and gives one order whatever the history
            sort_set(&Tree::READ, &mut members).map_err(|_| IdentitySensitive::MixedKinds)?;
            (CanonValue::Set(members.into()), Shape::Set(Box::new(shape)))
        }
        Value::Seq(xs, Dom::Tuple) => {
            admit::<CanonValue>(b, xs.len())?;
            let (elems, shapes) = canon_all(xs.iter(), b)?;
            let n = elems.len();
            let shape = FcnShape {
                keys: HashMap::from([(n, vec![Shape::Int; n])]),
                seqs: HashMap::from([(n, shapes)]),
                ..FcnShape::default()
            };
            (CanonValue::Seq(elems.into()), Shape::Fcn(Box::new(shape)))
        }
        Value::Seq(..) => return Err(wrong_class()),
        Value::Rec(fs, RecordForm::Record) if !fs.is_empty() => {
            admit::<(Atom, CanonValue)>(b, fs.len())?;
            let mut fields: Vec<(Atom, Value)> = fs.iter().cloned().collect();
            fields.sort_by(|x, y| x.0.cmp(&y.0));
            if fields.windows(2).any(|w| w[0].0 == w[1].0) {
                return Err(IdentitySensitive::InsertionOrder.into());
            }
            let (vals, shapes) = canon_all(fields.iter().map(|(_, x)| x), b)?;
            let names: Vec<Atom> = fields.into_iter().map(|(n, _)| n).collect();
            let n = names.len();
            let shape = FcnShape {
                keys: HashMap::from([(n, vec![Shape::Str; n])]),
                recs: HashMap::from([(names.clone(), shapes)]),
                ..FcnShape::default()
            };
            let rec: Vec<(Atom, CanonValue)> = names.into_iter().zip(vals).collect();
            (CanonValue::Rec(rec.into()), Shape::Fcn(Box::new(shape)))
        }
        Value::Rec(..) => return Err(wrong_class()),
        Value::Fun(kv, Dom::Listed) => {
            admit::<(CanonValue, CanonValue)>(b, kv.len())?;
            let (keys, key_shapes) = canon_all(kv.iter().map(|(k, _)| k), b)?;
            join_all(&key_shapes)?;
            let (vals, val_shapes) = canon_all(kv.iter().map(|(_, x)| x), b)?;
            let mut graph: Vec<(CanonValue, Shapes)> = keys
                .into_iter()
                .zip(key_shapes.into_iter().zip(vals.into_iter().zip(val_shapes)))
                .map(|(k, (ks, (x, xs)))| {
                    (
                        k,
                        Shapes {
                            key: ks,
                            val: (x, xs),
                        },
                    )
                })
                .collect();
            super::try_sort(&mut graph, &mut |x, y| cmp(&Tree::READ, &x.0, &y.0))
                .map_err(|_| IdentitySensitive::MixedKinds)?;
            if graph.windows(2).any(|w| w[0].0 == w[1].0) {
                return Err(IdentitySensitive::MixedKinds.into());
            }
            let seq_keys = graph
                .iter()
                .enumerate()
                .all(|(i, (k, _))| *k == CanonValue::Int(i as i32 + 1));
            let str_keys = graph.iter().all(|(k, _)| matches!(k, CanonValue::Str(_)));
            if graph.is_empty() || seq_keys || str_keys {
                // the canonical value of this function is a sequence or record, which
                // converts back to a tuple or record rather than this FcnRcdValue
                return Err(wrong_class());
            }
            let n = graph.len();
            let mut keys = Vec::with_capacity(n);
            let mut funs = Vec::with_capacity(n);
            let mut pairs = Vec::with_capacity(n);
            for (k, Shapes { key, val: (x, xs) }) in graph {
                keys.push(key);
                funs.push(xs);
                pairs.push((k, x));
            }
            let shape = FcnShape {
                keys: HashMap::from([(n, keys)]),
                funs: HashMap::from([(n, funs)]),
                ..FcnShape::default()
            };
            (CanonValue::Fun(pairs.into()), Shape::Fcn(Box::new(shape)))
        }
        Value::Fun(..) => return Err(wrong_class()),
        Value::Lazy(_) | Value::LazyFun(_) => return Err(IdentitySensitive::Lazy(class).into()),
    })
}

/// A function graph entry's shapes, carried through sorting the graph
#[derive(Clone)]
struct Shapes {
    key: Shape,
    val: (CanonValue, Shape),
}

/// The canonical values of `xs` and their shapes
fn canon_all<'v>(
    xs: impl Iterator<Item = &'v Value>,
    b: Budget<'_>,
) -> Result<(Vec<CanonValue>, Vec<Shape>), CanonError> {
    let (mut vals, mut shapes) = (Vec::new(), Vec::new());
    for x in xs {
        let (v, s) = canon(x, b)?;
        vals.push(v);
        shapes.push(s);
    }
    Ok((vals, shapes))
}
