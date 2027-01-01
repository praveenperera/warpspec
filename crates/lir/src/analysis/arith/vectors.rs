//! The arithmetic rules against `formal/vectors/lir-arithmetic.json`, which the proof in
//! `formal/lir-trap-parity` writes

use std::collections::BTreeSet;

use serde::Deserialize;

use super::{Bounds, Division, Shift, Trap};
use crate::interp::{Value, binary, intrinsic, unary};
use crate::ir::{BinOp, Int, Intrinsic, UnOp};

const INTS: [Int; 10] = [
    Int::I8,
    Int::I16,
    Int::I32,
    Int::I64,
    Int::I128,
    Int::U8,
    Int::U16,
    Int::U32,
    Int::U64,
    Int::U128,
];

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Vectors {
    division: Vec<DivisionRow>,
    arithmetic: Vec<ArithmeticRow>,
    unary: Vec<UnaryRow>,
    shift: Vec<ShiftRow>,
    index: Vec<IndexRow>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct DivisionRow {
    #[serde(rename = "type")]
    int: String,
    x: String,
    y: String,
    div: Outcome,
    rem: Outcome,
    div_euclid: Outcome,
    rem_euclid: Outcome,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ArithmeticRow {
    #[serde(rename = "type")]
    int: String,
    x: String,
    y: String,
    add: String,
    sub: String,
    mul: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct UnaryRow {
    #[serde(rename = "type")]
    int: String,
    x: String,
    neg: String,
    abs: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ShiftRow {
    #[serde(rename = "type")]
    int: String,
    x: String,
    amount: String,
    shl: String,
    shr: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct IndexRow {
    #[serde(rename = "type")]
    int: String,
    len: u64,
    index: String,
    slot: Outcome,
}

#[derive(Debug, Deserialize)]
#[serde(rename_all = "snake_case")]
enum Outcome {
    Value(String),
    Trap(Cause),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "snake_case")]
enum Cause {
    Zero,
    Overflow,
    Bounds,
}

impl Outcome {
    fn read(&self, int: Int) -> Result<i128, Cause> {
        match self {
            Self::Value(v) => Ok(number(int, v)),
            Self::Trap(cause) => Err(*cause),
        }
    }
}

impl From<Trap> for Cause {
    fn from(trap: Trap) -> Self {
        match trap {
            Trap::DivideByZero => Self::Zero,
            Trap::DivideOverflow => Self::Overflow,
        }
    }
}

fn load() -> Vectors {
    let path = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../formal/vectors/lir-arithmetic.json"
    );
    let text = std::fs::read_to_string(path).unwrap_or_else(|e| panic!("{path}: {e}"));
    serde_json::from_str(&text).unwrap_or_else(|e| panic!("{path}: {e}"))
}

fn int(name: &str) -> Int {
    INTS.into_iter()
        .find(|i| i.rust_name() == name)
        .unwrap_or_else(|| panic!("no integer type {name}"))
}

/// `text` as the IR holds a value of type `int`, refusing one outside the type
fn number(int: Int, text: &str) -> i128 {
    let v = match int {
        Int::U128 => text.parse::<u128>().map(|v| v as i128),
        _ => text.parse::<i128>(),
    }
    .unwrap_or_else(|e| panic!("{text}: {e}"));
    assert_eq!(int.wrap(v), v, "{text} is not a {int:?}");
    v
}

/// Asserts that the rows cover `want` in every type
fn covers<T: Ord + std::fmt::Debug>(rows: BTreeSet<(&str, T)>, want: impl Fn(Int) -> Vec<T>) {
    for int in INTS {
        for case in want(int) {
            let key = (int.rust_name(), case);
            assert!(rows.contains(&key), "no row for {key:?}");
        }
    }
}

#[test]
fn division_gives_the_proven_value_or_trap() {
    let rows = load().division;
    for row in &rows {
        let i = int(&row.int);
        let (x, y) = (number(i, &row.x), number(i, &row.y));
        for (division, want) in [
            (Division::of_binary(BinOp::Div, i), &row.div),
            (Division::of_binary(BinOp::Rem, i), &row.rem),
            (
                Division::of_intrinsic(Intrinsic::DivEuclid, i),
                &row.div_euclid,
            ),
            (
                Division::of_intrinsic(Intrinsic::RemEuclid, i),
                &row.rem_euclid,
            ),
        ] {
            let division = division.expect("a division");
            let got = division.apply(x, y).map(|v| i.wrap(v)).map_err(Cause::from);
            assert_eq!(got, want.read(i), "{division:?} of {x} by {y}");
        }
    }
    let pairs = rows
        .iter()
        .map(|r| {
            (
                &*r.int,
                (number(int(&r.int), &r.x), number(int(&r.int), &r.y)),
            )
        })
        .collect();
    covers(pairs, |i| {
        let (min, max) = (i.min(), i.wrap(-1));
        match i.signed() {
            true => vec![
                (min, 0),
                (0, 0),
                (min, -1),
                (min, 1),
                (min + 1, -1),
                (-7, 3),
            ],
            false => vec![(0, 0), (max, 0), (max, max), (max, 1)],
        }
    });
}

#[test]
fn least_signed_values_trap_by_minus_one() {
    for (i, min) in [
        (Int::I8, i128::from(i8::MIN)),
        (Int::I16, i128::from(i16::MIN)),
        (Int::I32, i128::from(i32::MIN)),
        (Int::I64, i128::from(i64::MIN)),
        (Int::I128, i128::MIN),
    ] {
        for op in [BinOp::Div, BinOp::Rem] {
            let division = Division::of_binary(op, i).expect("a division");
            assert_eq!(division.apply(min, -1), Err(Trap::DivideOverflow), "{i:?}");
            assert_eq!(division.apply(min, 0), Err(Trap::DivideByZero), "{i:?}");
            assert!(division.apply(min + 1, -1).is_ok(), "{i:?}");
        }
    }
}

#[test]
fn shifts_mask_the_amount_as_proven() {
    let rows = load().shift;
    for row in &rows {
        let i = int(&row.int);
        let x = number(i, &row.x);
        let n: i128 = row.amount.parse().expect("an amount");
        for (shift, want) in [(Shift::left(i), &row.shl), (Shift::right(i), &row.shr)] {
            assert_eq!(
                i.wrap(shift.apply(x, n)),
                number(i, want),
                "{shift:?} of {x} by {n}"
            );
        }
    }
    let amounts = rows
        .iter()
        .map(|r| (&*r.int, r.amount.parse::<i128>().expect("an amount")))
        .collect();
    covers(amounts, |i| {
        let width = i128::from(i.bits());
        vec![-1, 0, 1, width - 1, width, width + 1]
    });
}

#[test]
fn indices_are_in_bounds_as_proven() {
    for row in load().index {
        let i = int(&row.int);
        let index = number(i, &row.index);
        let got = Bounds(row.len).position(index).ok_or(Cause::Bounds);
        assert_eq!(
            got.map(i128::from),
            row.slot.read(Int::U64),
            "index {index} of {i:?} into {}",
            row.len
        );
    }
}

#[test]
fn wrapping_operations_give_the_proven_value() {
    let vectors = load();
    for row in &vectors.arithmetic {
        let i = int(&row.int);
        let (x, y) = (number(i, &row.x), number(i, &row.y));
        for (op, want) in [
            (BinOp::Add, &row.add),
            (BinOp::Sub, &row.sub),
            (BinOp::Mul, &row.mul),
        ] {
            assert_eq!(
                binary(op, Value::Int(i, x), Value::Int(i, y)),
                Ok(Value::Int(i, number(i, want))),
                "{op:?} of {x} and {y}"
            );
        }
    }
    for row in &vectors.unary {
        let i = int(&row.int);
        let x = Value::Int(i, number(i, &row.x));
        let want = |text| Ok(Value::Int(i, number(i, text)));
        assert_eq!(unary(UnOp::Neg, x.clone()), want(&row.neg), "-{x:?}");
        // the interpreter refuses the absolute value of an unsigned type
        if i.signed() {
            assert_eq!(intrinsic(Intrinsic::Abs, &[x]), want(&row.abs));
        }
    }
}
