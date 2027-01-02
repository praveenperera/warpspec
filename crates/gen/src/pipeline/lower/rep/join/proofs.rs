use super::{Form, Join, Kind, decide, masks, rank, ranks};

fn scalar() -> Form {
    match kani::any::<u8>() {
        0 => Form::Scalar(Kind::Bool),
        1 => Form::Scalar(Kind::Int),
        2 => Form::Scalar(Kind::Str),
        3 => Form::Scalar(Kind::Model),
        4 => Form::Scalar(Kind::Symbol),
        _ => Form::Handle,
    }
}

fn accepts(target: Form, source: Form) -> bool {
    matches!((target, source), (Form::Scalar(x), Form::Scalar(y)) if x == y)
        || matches!(target, Form::Handle)
        || matches!(
            (target, source),
            (
                Form::Scalar(Kind::Symbol),
                Form::Scalar(Kind::Model | Kind::Str)
            )
        )
}

fn scalar_round_trip(source: Form, target: Form, value: i64) {
    if let (Form::Scalar(kind @ (Kind::Str | Kind::Model)), Form::Scalar(Kind::Symbol)) =
        (source, target)
    {
        let models = kani::any::<u32>();
        let rank = value as u32;
        kani::assume(if kind == Kind::Model {
            rank < models
        } else {
            rank < u32::MAX - models
        });
        let encoded = rank + super::symbol_offset(kind, models).unwrap();
        let decoded = if encoded < models {
            (Kind::Model, encoded)
        } else {
            (Kind::Str, encoded - models)
        };
        assert!(decoded == (kind, rank));
    } else {
        assert!(source == target || target == Form::Handle);
    }
}

#[kani::proof]
#[kani::unwind(6)]
fn scalar_joins() {
    let a = scalar();
    let b = scalar();
    let arena: bool = kani::any();
    let handles = matches!(a, Form::Handle) || matches!(b, Form::Handle);
    let value: i64 = kani::any();
    let compatible = (arena || !handles) && (accepts(a, b) || accepts(b, a));
    let check = |x, y| {
        let join = decide(x, y, arena);
        assert!((join != Join::Incompatible) == compatible);
        if compatible {
            assert!(matches!(join, Join::Left | Join::Right));
            let target = if join == Join::Left { x } else { y };
            assert!(accepts(target, a) && accepts(target, b));
            scalar_round_trip(a, target, value);
            scalar_round_trip(b, target, value);
        }
    };
    check(a, b);
    check(b, a);
    kani::cover!(handles && compatible);
    kani::cover!(handles && !arena && !compatible);
    kani::cover!(
        matches!(a, Form::Scalar(Kind::Bool))
            && matches!(b, Form::Scalar(Kind::Int))
            && !compatible
    );
}

struct Universe {
    atoms: [u8; 4],
    len: usize,
}

impl Universe {
    fn any() -> Self {
        let atoms: [u8; 4] = kani::any();
        let len = kani::any::<u8>() as usize;
        kani::assume(len <= 4);
        let mut seen = 0u8;
        let mut i = 0;
        while i < len {
            kani::assume(atoms[i] < 4);
            let bit = 1 << atoms[i];
            kani::assume(seen & bit == 0);
            seen |= bit;
            i += 1;
        }
        Self { atoms, len }
    }

    fn values(&self) -> &[u8] {
        self.atoms.get(..self.len).unwrap()
    }

    fn full(&self) -> u8 {
        (1 << self.len) - 1
    }

    fn subset(&self) -> u8 {
        kani::any::<u8>() & self.full()
    }

    fn decode(&self, bits: u8) -> u8 {
        let mut set = 0;
        let mut i = 0;
        while i < self.len {
            if bits & (1 << i) != 0 {
                set |= 1 << self.atoms[i];
            }
            i += 1;
        }
        set
    }
}

#[kani::proof]
#[kani::unwind(6)]
fn rank_conversion() {
    let a = Universe::any();
    let b = Universe::any();
    let bits = a.subset();
    let mut allowed = 0;
    let mut moved = 0;
    ranks(
        a.values(),
        |x| rank(b.values(), x),
        |i, j| {
            assert!(i < a.len && j < b.len && a.atoms[i] == b.atoms[j]);
            assert!(allowed & (1 << i) == 0);
            allowed |= 1 << i;
            if bits & (1 << i) != 0 {
                assert!(moved & (1 << j) == 0);
                moved |= 1 << j;
            }
        },
    );
    let source = a.decode(bits);
    let domain = b.decode(b.full());
    assert!(b.decode(moved) == source & domain);
    assert!((bits & !allowed == 0) == (source & !domain == 0));
    kani::cover!(source != 0 && bits != moved && bits & !allowed == 0);
    kani::cover!(source != 0 && moved == 0);
}

fn check_masks(a: &Universe, b: &Universe) {
    let left = a.decode(a.full());
    let right = b.decode(b.full());
    let choice = masks(a.values(), b.values());
    let bits = a.subset();
    let value = a.decode(bits);
    match choice {
        Join::Left => assert!(right & !left == 0),
        Join::Right => {
            assert!(left & !right == 0);
            let mut converted = 0;
            ranks(
                a.values(),
                |x| rank(b.values(), x),
                |i, j| {
                    converted |= ((bits >> i) & 1) << j;
                },
            );
            assert!(b.decode(converted) == value);
        }
        Join::Members(n) => {
            assert!(n >= a.len && n >= b.len);
            assert!(left & !right != 0 && right & !left != 0);
            assert!(member_list(value, n) == value);
        }
        _ => panic!(),
    }
}

#[kani::proof]
#[kani::unwind(6)]
fn mask_joins() {
    let a = Universe::any();
    let b = Universe::any();
    check_masks(&a, &b);
    check_masks(&b, &a);
    let x = a.decode(a.full());
    let y = b.decode(b.full());
    kani::cover!(x == 0 && y != 0);
    kani::cover!(x != 0 && y != 0 && x & y == 0);
    kani::cover!(x & y != 0 && x & !y != 0 && y & !x != 0);
    kani::cover!(x == 15 && y == 15 && a.atoms[0] != b.atoms[0]);
}

fn member_list(set: u8, cap: usize) -> u8 {
    let mut list = [0; 4];
    let mut len = 0;
    let mut atom = 0;
    while atom < 4 {
        if set & (1 << atom) != 0 {
            assert!(len < cap);
            list[len] = atom;
            len += 1;
        }
        atom += 1;
    }
    let mut decoded = 0;
    let mut i = 0;
    while i < len {
        decoded |= 1 << list[i];
        i += 1;
    }
    decoded
}

#[kani::proof]
#[kani::unwind(6)]
fn member_joins() {
    let domain = Universe::any();
    let bits = domain.subset();
    let left = domain.decode(bits);
    let right = kani::any::<u8>() & 15;
    let count = right.count_ones();
    let cap: u32 = kani::any();
    kani::assume(count <= cap && cap <= 4);
    let other = Form::Members(cap);
    let mask: bool = kani::any();
    let first = if mask {
        Form::Mask(domain.len)
    } else {
        Form::Members(domain.len as u32)
    };
    let arena = kani::any();
    let check = |choice, swapped: bool| {
        let capacity = match choice {
            Join::Members(n) => n,
            Join::Left | Join::Right => {
                if (choice == Join::Left) != swapped {
                    assert!(cap == 0);
                    domain.len
                } else {
                    assert!(domain.len == 0);
                    cap as usize
                }
            }
            _ => panic!(),
        };
        assert!(capacity == domain.len.max(cap as usize));
        assert!(member_list(left, capacity) == left);
        assert!(member_list(right, capacity) == right);
    };
    check(decide(first, other, arena), false);
    check(decide(other, first, arena), true);
    kani::cover!(mask && count == cap && cap == 4);
    kani::cover!(!mask && count == cap && cap == 0 && left != 0);
    kani::cover!(mask && left & right != 0 && left != right);
}

#[kani::proof]
#[kani::unwind(6)]
fn nested_sequences() {
    let ac = kani::any::<u8>() % 3;
    let bc = kani::any::<u8>() % 3;
    let a = Form::Sequence(ac.into());
    let b = Form::Sequence(bc.into());
    let arena = kani::any();
    let left: [u8; 2] = kani::any();
    let right: [u8; 2] = kani::any();
    let al: u8 = kani::any();
    let bl: u8 = kani::any();
    kani::assume(al <= ac && bl <= bc);
    let check = |choice, swapped: bool| {
        let (cap, inner) = match choice {
            Join::Sequence(n) => {
                let (x, y) = if swapped { (4, 2) } else { (2, 4) };
                let Join::Members(inner) = decide(Form::Members(x), Form::Members(y), arena) else {
                    panic!();
                };
                (n, inner)
            }
            Join::Left | Join::Right => {
                if (choice == Join::Left) != swapped {
                    assert!(bc == 0);
                    (ac.into(), 2)
                } else {
                    assert!(ac == 0);
                    (bc.into(), 4)
                }
            }
            _ => panic!(),
        };
        assert!(cap == u32::from(ac.max(bc)));
        let convert = |values: [u8; 2], len: u8, source_cap: u32| {
            assert!(u32::from(len) <= cap);
            let mut encoded = [0; 2];
            let mut i = 0;
            while i < len as usize {
                let set = values[i] & 15;
                kani::assume(set.count_ones() <= source_cap);
                encoded[i] = member_list(set, inner);
                assert!(encoded[i] == set);
                i += 1;
            }
        };
        convert(left, al, 2);
        convert(right, bl, 4);
    };
    check(decide(a, b, arena), false);
    check(decide(b, a, arena), true);
    kani::cover!(ac == 0 && bl == 2);
    kani::cover!(al == 2 && bl == 2);
}

#[kani::proof]
fn boolean_padding() {
    let cap: u32 = kani::any();
    let list = Form::Members(cap);
    let bits = Form::Bits(Kind::Bool, 2);
    let arena = kani::any();
    if cap == 0 {
        assert!(decide(list, bits, arena) == Join::Right);
        assert!(decide(bits, list, arena) == Join::Left);
    } else {
        assert!(decide(list, bits, arena) == Join::Incompatible);
        assert!(decide(bits, list, arena) == Join::Incompatible);
    }
    kani::cover!(cap == 0);
    kani::cover!(cap == 1 && !arena);
}

#[kani::proof]
fn atom_words_take_room_for_either_set() {
    let kind = match kani::any::<u8>() {
        0 => Kind::Bool,
        1 => Kind::Int,
        2 => Kind::Str,
        3 => Kind::Model,
        _ => Kind::Symbol,
    };
    let atoms: u32 = kani::any();
    let members: u32 = kani::any();
    kani::assume(atoms <= 64 && members != 0);
    let word = Form::Bits(kind, atoms);
    let arena = kani::any();
    for other in [Form::Mask(members as usize), Form::Members(members)] {
        for join in [decide(word, other, arena), decide(other, word, arena)] {
            if matches!(kind, Kind::Str | Kind::Model) {
                assert!(join == Join::Members(atoms.max(members) as usize));
            } else {
                assert!(join == Join::Incompatible);
            }
        }
    }
    kani::cover!(kind == Kind::Str && members > atoms);
    kani::cover!(kind == Kind::Model && members < atoms);
}
