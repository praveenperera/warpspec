//! The one boundary from TLC's object model into canonical values
//!
//! [`Value::to_canon`] reads a [`Value`] into a [`CanonValue`] of a [`Tree`] exactly when the
//! canonical value behaves as TLC's object does under every operation the core defines: it
//! admits only the Java classes the canonical form stands for (a set enumeration TLC has
//! normalized, an interval, a tuple or nonempty function on the interval 1..n, a record whose
//! fields all print as names, and a function
//! on its listed keys that is neither a sequence nor a record), and only collections whose
//! members or keys are all comparable. An interval and the enumeration of its members compare,
//! hash, walk and test membership alike, and differ only in how TLC prints them (`1..2`) and in
//! which it builds a `UNION` or a function on, so a reader of the canonical set must not assume
//! either class. It reads the value as it is, never forcing a lazy set, normalizing an
//! order or guessing which operand TLC would make the receiver, and it publishes nothing
//! back into the value. Anything else is declined ([`Decline`]), for the reference evaluator
//! to answer

use warpspec_value::R;
use warpspec_value::canon::{
    AdmissionError, CanonValue, CheckError, Decline, Function, Name, Node, OpError, Reader, Tree,
    prints_as_record,
};
use warpspec_value::is_name;

use crate::val::interval_len;
use crate::{Atom, Budget, Dom, Interner, Normalization, RecordForm, RuntimeClass, Value};

/// The most members an interval is admitted with. TLC never lists one, so a constant such as
/// `0..1000000000` costs it nothing, while its canonical value lists every member
const MAX_INTERVAL: u64 = 4096;

impl Value {
    /// The canonical value of this value in `tree`, whose names take the ranks `interner`
    /// gave them, or why it has none
    ///
    /// Every string and model value inside must be an atom of `interner` whose rank TLC's order
    /// fixes ([`Interner::can_snapshot_order`]); the tree must rank each name it already holds
    /// as `interner` does, and must not have made a name of its own that `interner` ranks
    /// differently. Reading the value raises no error TLC would raise: a value TLC has not
    /// normalized is declined, not normalized here
    pub fn to_canon(
        &self,
        interner: &Interner,
        tree: &Tree,
        b: Budget<'_>,
    ) -> Result<CanonValue, AdmissionError> {
        Admit { interner, tree, b }.value(self)
    }

    /// Reconstructs a normalized TLC [`Value`] from a [`CanonValue`], interning every string
    /// and model value into `interner`
    pub fn from_canon(v: &CanonValue, interner: &Interner, b: Budget<'_>) -> R<Value> {
        b.tick()?;
        match v.node() {
            Node::Bool(x) => Ok(Value::Bool(x)),
            Node::Int(i) => Ok(Value::Int(i64::from(i))),
            Node::Str(s) => Ok(Value::Str(interner.atom(s.as_str()))),
            Node::Model(m) => Ok(Value::Model(interner.atom(m.as_str()))),
            Node::Set(xs) => {
                b.admit_items::<Value>(xs.len())?;
                let members = xs
                    .iter()
                    .map(|x| Self::from_canon(x, interner, b))
                    .collect::<R<Vec<_>>>()?;
                Value::set_unsized(members, b, true)
            }
            Node::Seq(xs) => {
                b.admit_items::<Value>(xs.len())?;
                let elems = xs
                    .iter()
                    .map(|x| Self::from_canon(x, interner, b))
                    .collect::<R<Vec<_>>>()?;
                Value::seq(elems, b)
            }
            Node::Rec(fs) => {
                b.admit_items::<(Atom, Value)>(fs.len())?;
                let fields = fs
                    .iter()
                    .map(|(n, x)| {
                        Ok((interner.atom(n.as_str()), Self::from_canon(x, interner, b)?))
                    })
                    .collect::<R<Vec<_>>>()?;
                // canonical records also store functions on arbitrary string keys
                let form = if prints_as_record(&Reader, fs) {
                    RecordForm::Record
                } else {
                    RecordForm::Function
                };
                Value::rec_with_form(fields, form, b)
            }
            Node::Fun(kv) => {
                b.admit_items::<(Value, Value)>(kv.len())?;
                let pairs = kv
                    .iter()
                    .map(|(k, x)| {
                        Ok((
                            Self::from_canon(k, interner, b)?,
                            Self::from_canon(x, interner, b)?,
                        ))
                    })
                    .collect::<R<Vec<_>>>()?;
                Value::fun(pairs, Dom::Listed, b)
            }
        }
    }
}

/// One walk of [`Value::to_canon`]
struct Admit<'a, 'b> {
    interner: &'a Interner,
    tree: &'a Tree,
    b: Budget<'b>,
}

impl Admit<'_, '_> {
    fn value(&self, v: &Value) -> Result<CanonValue, AdmissionError> {
        self.b.tick()?;
        if let Some((lo, hi)) = v.interval() {
            return self.interval(lo, hi);
        }
        let class = v.runtime_class();
        match v.normalization() {
            Normalization::Normalized => {}
            Normalization::Insertion => {
                return Err(identity(format!(
                    "TLC has yet to normalize the order of this {class:?}"
                )));
            }
            Normalization::Lazy => {
                return Err(identity(format!(
                    "TLC keeps this {class:?} unlisted or unbuilt"
                )));
            }
        }
        match v {
            Value::Bool(x) => Ok(self.tree.bool(*x)),
            Value::Int(i) => match i32::try_from(*i) {
                Ok(i) => Ok(self.tree.int(i)),
                Err(_) => Err(AdmissionError::IntegerWidth(*i)),
            },
            Value::Str(s) => Ok(self.tree.str(self.name(s)?)?),
            Value::Model(m) => Ok(self.tree.model(self.name(m)?)?),
            Value::Set(xs) => {
                self.b.admit_items::<CanonValue>(xs.len())?;
                let members = xs.iter().map(|x| self.value(x)).collect::<Result<_, _>>()?;
                built(self.tree.set(members))
            }
            // An interval function on 1..n has the tuple's key checks, order and display.
            // Only the empty tuple also converts to a record. Listed keys do not have
            // the interval's comparison rules, even when they happen to be 1 through n.
            Value::Seq(xs, dom)
                if *dom == Dom::Tuple || (*dom == Dom::Interval && !xs.is_empty()) =>
            {
                self.b.admit_items::<CanonValue>(xs.len())?;
                let elems = xs.iter().map(|x| self.value(x)).collect::<Result<_, _>>()?;
                built(self.tree.seq(elems))
            }
            Value::Rec(fs, RecordForm::Record) if !fs.is_empty() => {
                // a RecordValue prints its fields verbatim, and a canonical record prints as
                // the function it is, with fields only when every one is a name
                if let Some((bad, _)) = fs.iter().find(|(n, _)| !is_name(n.as_str())) {
                    return Err(identity(format!(
                        "a record with field {bad:?}, which TLC prints verbatim"
                    )));
                }
                self.b.admit_items::<(Name, CanonValue)>(fs.len())?;
                let fields = fs
                    .iter()
                    .map(|(n, x)| Ok((self.name(n)?, self.value(x)?)))
                    .collect::<Result<_, AdmissionError>>()?;
                built(self.tree.record(fields))
            }
            Value::Fun(kv, Dom::Listed) => {
                self.b.admit_items::<(CanonValue, CanonValue)>(kv.len())?;
                let graph: Vec<_> = kv
                    .iter()
                    .map(|(k, x)| Ok((self.value(k)?, self.value(x)?)))
                    .collect::<Result<_, AdmissionError>>()?;
                let n = graph.len();
                let f = Function::new(self.tree, graph).map_err(|e| match e {
                    // a duplicate key is a broken object, not an error TLC raises reading it
                    CheckError::Tlc(f) => AdmissionError::Decline(Decline::Layout(f.to_string())),
                    CheckError::Decline(d) => AdmissionError::Decline(d),
                })?;
                match &f {
                    Function::Fun(g) if g.graph().len() == n => Ok(f.build()?),
                    Function::Fun(_) => Err(Decline::Layout(
                        "a function object that lists a key twice".into(),
                    )
                    .into()),
                    // TLC holds this FcnRcdValue apart from the tuple or record that is its
                    // canonical form, and compares and prints it differently
                    Function::Seq(_) | Function::Rec(_) => Err(identity(format!(
                        "a {:?} whose canonical form is a sequence or record",
                        RuntimeClass::FcnRcd
                    ))),
                }
            }
            Value::Seq(..) | Value::Rec(..) | Value::Fun(..) => Err(identity(format!(
                "a {class:?} built in a form the canonical value does not keep"
            ))),
            // a set enumeration TLC has sorted in place is the set of its members, as one it
            // was built sorted: nothing reads its written order again
            Value::Lazy(l) if let Some(members) = l.sorted_literal() => {
                self.b.admit_items::<CanonValue>(members.len())?;
                let members = members
                    .iter()
                    .map(|x| self.value(x))
                    .collect::<Result<_, _>>()?;
                built(self.tree.set(members))
            }
            Value::Lazy(_) | Value::LazyFun(_) => Err(identity(format!(
                "TLC keeps this {class:?} unlisted or unbuilt"
            ))),
        }
    }

    /// The set of the members of `lo..hi`
    fn interval(&self, lo: i64, hi: i64) -> Result<CanonValue, AdmissionError> {
        let len = interval_len(lo, hi);
        if len > MAX_INTERVAL {
            return Err(identity(format!(
                "an interval of {len} members, which TLC never lists"
            )));
        }
        let bound = |i: i64| i32::try_from(i).map_err(|_| AdmissionError::IntegerWidth(i));
        // an empty interval's bounds are read too, as TLC's own 32-bit ones are
        let (lo, hi) = (bound(lo)?, bound(hi)?);
        self.b.admit_items::<CanonValue>(len as usize)?;
        built(self.tree.set((lo..=hi).map(|i| self.tree.int(i)).collect()))
    }

    /// The tree's name for `a`, at the rank `a` has in the interner's order
    fn name(&self, a: &Atom) -> Result<Name, Decline> {
        if a.interner_id() == 0 {
            return Err(Decline::NameOrder(format!(
                "{a:?} is staged, outside every interner"
            )));
        }
        if self.interner.get(a.as_str()).as_ref() != Some(a) {
            return Err(Decline::NameOrder(format!(
                "{a:?} belongs to another interner"
            )));
        }
        if !self.interner.can_snapshot_order() && a.rank() >= self.interner.known_prefix() {
            return Err(Decline::NameOrder(format!(
                "{a:?} was interned after names whose order TLC's environment decides"
            )));
        }
        let rank = u32::try_from(a.rank())
            .map_err(|_| Decline::NameOrder(format!("{a:?} ranks past u32")))?;
        self.tree.names().ranked(a.as_str(), rank)
    }
}

fn identity(why: String) -> AdmissionError {
    AdmissionError::Decline(Decline::Identity(why))
}

/// A compound value the tree built, where a TLC error from building it means the object was
/// broken (a key or field given twice), not that TLC raises one
fn built(r: Result<CanonValue, OpError>) -> Result<CanonValue, AdmissionError> {
    r.map_err(|e| match e {
        OpError::Tlc(f) => AdmissionError::Decline(Decline::Layout(f.to_string())),
        OpError::Decline(d) => AdmissionError::Decline(d),
        OpError::Stop(s) => AdmissionError::Stop(s),
    })
}
