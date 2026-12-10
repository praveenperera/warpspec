//! TLC's 64-bit fingerprints (`tlc2.util.FP64`): its polynomials, of which `-fp N` picks the
//! one TLC fingerprints with and `TLCGet("config").fingerprint` reports, and the fingerprints
//! of the values a Java hash map keys by, whose `hashCode` folds them
//! (`tlc2.value.impl.Value.hashCode`)

/// The polynomials, each as the Java long TLC prints
pub const POLYS: [i64; 131] = [
    -7992595565342442794,
    -2699332217222594175,
    -4598430943791379041,
    -3019739338591406062,
    -4107963342645125260,
    -2515093551313386284,
    -776505536601402557,
    -5630083135614502665,
    -5254575548073654734,
    -2327445340997796541,
    -4882326079550032221,
    -2615270644067662454,
    -775008587996898081,
    -3864272197278230456,
    -9158070649602106719,
    -6101220841033661071,
    -4672680293510637099,
    -7810615416689784242,
    -5219208432626862671,
    -8360777200461061214,
    -1390698851726181805,
    -419610530161549174,
    -5412757708991914716,
    -5783355893217150078,
    -7439549329653649681,
    -2195228445618577884,
    -400314349269779072,
    -8570009277684955799,
    -3497100286267038746,
    -1486686929982606155,
    -7856540860260807595,
    -6198151276665267479,
    -8887938262783927330,
    -1453422371545293086,
    -6692414561611172656,
    -6371809181269344695,
    -2749998840421264870,
    -7915153096708349877,
    -338744388332153299,
    -6297374585171501888,
    -5523088617805144195,
    -7939644929312186686,
    -1124655544753184592,
    -3792770428913307562,
    -3281234478852038216,
    -4892463364675254365,
    -2217832603206668234,
    -1331374287250686233,
    -7267523466606867786,
    -1738321455462685282,
    -6150802277380229060,
    -110113725235445376,
    -4457128072119866268,
    -3624671914112399857,
    -4182571553282356575,
    -6804213555496406219,
    -6569412558207616258,
    -4533627881549836176,
    -1392269234450390036,
    -4985513195125133560,
    -2388718663239152830,
    -7346272704004454181,
    -7312961309885046341,
    -5254431361206867195,
    -990652367664475459,
    -5209471475080475700,
    -5532212174813790233,
    -2644902469694984290,
    -2000688556195925322,
    -1665820305993667152,
    -3342085367906296698,
    -7564694082789388165,
    -5718631349457502426,
    -6726535006146817876,
    -1970522998145721530,
    -1843942613412389290,
    -2239846009696965701,
    -6288268672470903517,
    -4704458737221873887,
    -2903040481684477777,
    -8830960495520397895,
    -1736201464746712572,
    -6486013831446214924,
    -5118025515346833515,
    -5475128067245503664,
    -1388890570226085940,
    -2266513791608236321,
    -2963220520140972714,
    -673278291838526045,
    -399491431216514107,
    -6866103513044862948,
    -8324780541890576965,
    -4228476923883220959,
    -5731449652569774110,
    -7861979307350773445,
    -5779900630015930330,
    -1042795336841932406,
    -538788514646451924,
    -3267309680961036418,
    -3033274552568566369,
    -4991703735361978865,
    -3027395882654934139,
    -6106175853669704702,
    -5210324884174482454,
    -372280819128404427,
    -7627993098881222211,
    -8587394804323399534,
    -3411737919000533220,
    -4818836799761841740,
    -8897708142162611478,
    -2247154345763986796,
    -8160912105029609286,
    -709725579108489918,
    -2968847426337416759,
    -4850979823886965104,
    -7889888261561005066,
    -6024846458603998795,
    -2968976614455703520,
    -1025136612270310441,
    -6037682727139788891,
    -4824965849458527978,
    -7765771248582875730,
    -1952252023502360901,
    -1645419755945995996,
    -5782093672904635258,
    -2312513459318282133,
    -8418937898626476469,
    -9187706222534533617,
    -6643529451767645187,
    -8909386485861945547,
    -7929249073132661339,
];

/// The type code TLC extends a fingerprint by before a Boolean (`ValueConstants.BOOLVALUE`)
const BOOL_VALUE: u8 = 0;

/// The type code TLC extends a fingerprint by before an integer (`ValueConstants.INTVALUE`)
const INT_VALUE: u8 = 1;

/// The type code TLC extends a fingerprint by before a string (`ValueConstants.STRINGVALUE`)
const STRING_VALUE: u8 = 3;

/// The type code TLC extends a fingerprint by before a set (`ValueConstants.SETENUMVALUE`)
const SET_ENUM_VALUE: u8 = 5;

/// The type code TLC extends a fingerprint by before a function, record or tuple
/// (`ValueConstants.FCNRCDVALUE`)
const FCN_RCD_VALUE: u8 = 9;

/// A value Java's hash maps key by, as TLC holds it
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Key<'a> {
    /// An `IntValue`
    Int(i32),
    /// A `StringValue`
    Str(&'a str),
}

/// TLC's fingerprints under one polynomial
#[derive(Clone, Debug)]
pub struct Fp64 {
    poly: i64,
    /// `ByteModTable_7`
    table: [i64; 256],
}

impl Fp64 {
    /// Fingerprints under the polynomial `-fp index` picks, None past the last
    pub fn new(index: usize) -> Option<Self> {
        let poly = *POLYS.get(index)?;
        // FP64.Init: the powers of x up to 71, of which the table needs the 7th byte's
        let mut powers = [0i64; 72];
        let mut t: i64 = i64::MIN;
        for p in &mut powers {
            *p = t;
            let mask = if t & 1 != 0 { poly } else { 0 };
            t = ((t as u64) >> 1) as i64 ^ mask;
        }
        let mut table = [0i64; 256];
        for (j, slot) in table.iter_mut().enumerate() {
            for k in 0..8 {
                if j & (1 << k) != 0 {
                    *slot ^= powers[127 - 7 * 8 - k];
                }
            }
        }
        Some(Fp64 { poly, table })
    }

    /// Extends `fp` by the byte `b`
    fn byte(&self, fp: i64, b: u8) -> i64 {
        ((fp as u64) >> 8) as i64 ^ self.table[usize::from(b ^ fp as u8)]
    }

    /// Extends `fp` by the four bytes of `x`, least first
    fn int(&self, fp: i64, x: i32) -> i64 {
        x.to_le_bytes().iter().fold(fp, |fp, &b| self.byte(fp, b))
    }

    /// The fingerprint every value's extends (`FP64.New()`)
    pub fn start(&self) -> i64 {
        self.poly
    }

    /// `fp` extended by Boolean `b` (`BoolValue.fingerPrint`)
    pub fn bool_value(&self, fp: i64, b: bool) -> i64 {
        let fp = self.byte(fp, BOOL_VALUE);
        self.byte(fp, if b { b't' } else { b'f' })
    }

    /// `fp` extended by integer `x` (`IntValue.fingerPrint`), which is also how a tuple's
    /// index and each member of a function's interval domain extend it
    pub fn int_value(&self, fp: i64, x: i32) -> i64 {
        self.int(self.byte(fp, INT_VALUE), x)
    }

    /// `fp` extended by string `s` (`StringValue.fingerPrint`), which is also how a record's
    /// field name extends it
    pub fn string_value(&self, fp: i64, s: &str) -> i64 {
        let units: Vec<u16> = s.encode_utf16().collect();
        let fp = self.byte(fp, STRING_VALUE);
        // Java's `String.length` counts UTF-16 units, which its loop extends by their low
        // bytes; no Java string holds more units than an int counts
        let fp = self.int(fp, units.len() as i32);
        units.iter().fold(fp, |fp, &u| self.byte(fp, u as u8))
    }

    /// `fp` extended by the start of a set of `size` members (`SetEnumValue.fingerPrint`,
    /// which TLC lists every other set it fingerprints into), which its members then extend
    /// in TLC's order
    pub fn set_value(&self, fp: i64, size: i32) -> i64 {
        self.int(self.byte(fp, SET_ENUM_VALUE), size)
    }

    /// `fp` extended by the start of a function, record or tuple whose domain has `size`
    /// members (`FcnRcdValue`, `RecordValue` and `TupleValue.fingerPrint`, which agree), which
    /// each member of its domain then extends in TLC's order, followed by its value there
    pub fn fcn_value(&self, fp: i64, size: i32) -> i64 {
        self.int(self.byte(fp, FCN_RCD_VALUE), size)
    }

    /// The fingerprint of `k` (`Value.fingerPrint(FP64.New())`)
    pub fn fingerprint(&self, k: Key<'_>) -> i64 {
        match k {
            Key::Int(x) => self.int_value(self.poly, x),
            Key::Str(s) => self.string_value(self.poly, s),
        }
    }

    /// `k.hashCode()`: its fingerprint's two halves xored
    pub fn hash_code(&self, k: Key<'_>) -> i32 {
        let fp = self.fingerprint(k);
        (fp >> 32) as i32 ^ fp as i32
    }
}

/// The order a `java.util.HashMap` that `computeIfAbsent` filled lists keys in, the keys
/// given by their hash codes in the order they were first added, while it holds no more than
/// 12 keys and so keeps the 16 buckets it starts with: by bucket, and within a bucket the
/// latest first, as `computeIfAbsent` puts a new key at the head of its bucket. None past
/// 12 keys, where the map has grown
pub fn compute_if_absent_order(hashes: &[i32]) -> Option<Vec<usize>> {
    if hashes.len() > 12 {
        return None;
    }
    let bucket = |h: i32| {
        let h = h as u32;
        (h ^ (h >> 16)) & 15
    };
    let mut order: Vec<usize> = (0..hashes.len()).collect();
    order.sort_by_key(|&i| (bucket(hashes[i]), std::cmp::Reverse(i)));
    Some(order)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// TLC 2026-11-28's `TLCFP` of "0", "4", "hello", 42 and -7, the low halves of their
    /// fingerprints, under `-fp 0`, `-fp 7` and `-fp 130`
    #[test]
    fn fingerprints_are_tlcs() {
        let keys = [
            Key::Str("0"),
            Key::Str("4"),
            Key::Str("hello"),
            Key::Int(42),
            Key::Int(-7),
        ];
        for (index, want) in [
            (
                0,
                [
                    -2105558260,
                    -1190391672,
                    -1730004112,
                    451678074,
                    -1717022889,
                ],
            ),
            (
                7,
                [-801541976, -869733733, 2120318376, -1901494070, -310100653],
            ),
            (
                130,
                [-738944244, -1284289891, 1817521655, 1351682690, -1602525393],
            ),
        ] {
            let f = Fp64::new(index).expect("a polynomial");
            let got = keys.map(|k| f.fingerprint(k) as i32);
            assert_eq!(got, want, "-fp {index}");
        }
    }

    #[test]
    fn keys_sharing_a_bucket_list_latest_first() {
        // as Java 25 lists them: 0 in bucket 0, then 33, 17 and 1, all in bucket 1
        assert_eq!(
            compute_if_absent_order(&[1, 17, 33, 0]),
            Some(vec![3, 2, 1, 0])
        );
    }
}
