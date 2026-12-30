//! Whether JSON text spells a record the way the record writes itself
//!
//! Serde's buffered enum payloads accept positional structs, numeric tags and stray fields that
//! the typed parse then forgets. The record is serialized against the text it was parsed from,
//! token by token, so neither side is ever built as a tree. Whitespace, the order of an
//! object's fields and the escapes within a string are the only freedom the text has
use serde::ser::{
    Error, Impossible, Serialize, SerializeSeq, SerializeStruct, SerializeTuple,
    SerializeTupleStruct, Serializer,
};
use std::borrow::Cow;
use std::fmt::{self, Write as _};
use std::string::String;
use std::vec::Vec;

/// Whether `text`, already parsed as `record`, spells exactly the fields and values `record`
/// writes, each once
pub(super) fn spells<T: Serialize>(text: &[u8], record: &T) -> bool {
    let mut text = Text { bytes: text, at: 0 };
    record.serialize(&mut text).is_ok() && text.peek().is_none()
}

/// The text departs from the record, or the record has a shape no claim uses
#[derive(Debug)]
struct Mismatch;

impl fmt::Display for Mismatch {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("noncanonical shape")
    }
}

impl core::error::Error for Mismatch {}

impl Error for Mismatch {
    fn custom<T: fmt::Display>(_: T) -> Self {
        Self
    }
}

type Matched<T = ()> = Result<T, Mismatch>;

/// JSON the typed parse accepted, read up to `at`
struct Text<'a> {
    bytes: &'a [u8],
    at: usize,
}

/// Matches what is formatted into it against the bytes at the cursor
struct Token<'t, 'a>(&'t mut Text<'a>);

impl fmt::Write for Token<'_, '_> {
    fn write_str(&mut self, part: &str) -> fmt::Result {
        let text = &mut *self.0;
        if !text.bytes[text.at..].starts_with(part.as_bytes()) {
            return Err(fmt::Error);
        }
        text.at += part.len();
        Ok(())
    }
}

fn ends_scalar(byte: u8) -> bool {
    byte.is_ascii_whitespace() || matches!(byte, b',' | b':' | b'"' | b'[' | b']' | b'{' | b'}')
}

impl<'a> Text<'a> {
    fn peek(&mut self) -> Option<u8> {
        while let Some(byte) = self.bytes.get(self.at) {
            if !byte.is_ascii_whitespace() {
                return Some(*byte);
            }
            self.at += 1;
        }
        None
    }

    fn expect(&mut self, byte: u8) -> Matched {
        if self.peek() != Some(byte) {
            return Err(Mismatch);
        }
        self.at += 1;
        Ok(())
    }

    /// A number, a Boolean or null, whose whole token must be what `value` prints
    fn scalar(&mut self, value: impl fmt::Display) -> Matched {
        self.peek();
        write!(Token(self), "{value}").map_err(|_| Mismatch)?;
        match self.bytes.get(self.at) {
            Some(byte) if !ends_scalar(*byte) => Err(Mismatch),
            _ => Ok(()),
        }
    }

    fn string(&mut self) -> Matched<Cow<'a, str>> {
        self.expect(b'"')?;
        let bytes = self.bytes;
        let start = self.at;
        let mut escaped = false;
        loop {
            match bytes.get(self.at).ok_or(Mismatch)? {
                b'"' => break,
                b'\\' => {
                    escaped = true;
                    self.at += 2;
                }
                _ => self.at += 1,
            }
        }
        let end = self.at;
        self.at += 1;
        if escaped {
            serde_json::from_slice::<String>(&bytes[start - 1..=end])
                .map(Cow::Owned)
                .map_err(|_| Mismatch)
        } else {
            core::str::from_utf8(&bytes[start..end])
                .map(Cow::Borrowed)
                .map_err(|_| Mismatch)
        }
    }

    /// Moves past one value of any shape
    fn skip(&mut self) -> Matched {
        let mut depth = 0usize;
        loop {
            match self.peek().ok_or(Mismatch)? {
                b'{' | b'[' => {
                    self.at += 1;
                    depth += 1;
                }
                b'}' | b']' => {
                    self.at += 1;
                    depth = depth.checked_sub(1).ok_or(Mismatch)?;
                }
                b',' | b':' => {
                    self.at += 1;
                    continue;
                }
                b'"' => {
                    self.string()?;
                }
                _ => {
                    while self.bytes.get(self.at).is_some_and(|b| !ends_scalar(*b)) {
                        self.at += 1;
                    }
                }
            }
            if depth == 0 {
                return Ok(());
            }
        }
    }
}

/// An array whose elements match in order
struct Elements<'t, 'a> {
    text: &'t mut Text<'a>,
    first: bool,
}

impl Elements<'_, '_> {
    fn element<T: Serialize + ?Sized>(&mut self, value: &T) -> Matched {
        if !core::mem::take(&mut self.first) {
            self.text.expect(b',')?;
        }
        value.serialize(&mut *self.text)
    }

    fn close(self) -> Matched {
        self.text.expect(b']')
    }
}

/// An object whose fields match by name, in whatever order the text lists them
struct Fields<'t, 'a> {
    text: &'t mut Text<'a>,
    first: bool,
    /// How many fields the record writes, so how many the text can list before one of them
    len: usize,
    /// The fields the text listed ahead of the record's order, each with where its value starts
    ahead: Vec<(Cow<'a, str>, usize)>,
}

impl<'t, 'a> Fields<'t, 'a> {
    fn open(text: &'t mut Text<'a>, len: usize) -> Matched<Self> {
        text.expect(b'{')?;
        Ok(Self {
            text,
            first: true,
            len,
            ahead: Vec::new(),
        })
    }

    fn name(&mut self) -> Matched<Cow<'a, str>> {
        if !core::mem::take(&mut self.first) {
            self.text.expect(b',')?;
        }
        let name = self.text.string()?;
        self.text.expect(b':')?;
        Ok(name)
    }

    fn field<T: Serialize + ?Sized>(&mut self, key: &str, value: &T) -> Matched {
        if let Some(i) = self.ahead.iter().position(|(name, _)| name == key) {
            let (_, start) = self.ahead.swap_remove(i);
            let resume = core::mem::replace(&mut self.text.at, start);
            value.serialize(&mut *self.text)?;
            self.text.at = resume;
            return Ok(());
        }
        loop {
            let name = self.name()?;
            if name == key {
                return value.serialize(&mut *self.text);
            }
            if self.ahead.len() == self.len {
                return Err(Mismatch);
            }
            self.ahead.push((name, self.text.at));
            self.text.skip()?;
        }
    }

    fn close(self) -> Matched {
        if !self.ahead.is_empty() {
            return Err(Mismatch);
        }
        self.text.expect(b'}')
    }
}

macro_rules! sequence {
    ($($compound:ident :: $element:ident),*) => {$(
        impl $compound for Elements<'_, '_> {
            type Ok = ();
            type Error = Mismatch;

            fn $element<T: Serialize + ?Sized>(&mut self, value: &T) -> Matched {
                self.element(value)
            }

            fn end(self) -> Matched {
                self.close()
            }
        }
    )*};
}
sequence!(
    SerializeSeq::serialize_element,
    SerializeTuple::serialize_element,
    SerializeTupleStruct::serialize_field
);

impl SerializeStruct for Fields<'_, '_> {
    type Ok = ();
    type Error = Mismatch;

    fn serialize_field<T: Serialize + ?Sized>(&mut self, key: &'static str, value: &T) -> Matched {
        self.field(key, value)
    }

    fn end(self) -> Matched {
        self.close()
    }
}

macro_rules! scalars {
    ($($method:ident: $type:ty),*) => {$(
        fn $method(self, value: $type) -> Matched {
            self.scalar(value)
        }
    )*};
}

/// A claim holds no float, byte string, map or externally tagged payload, so a record that
/// gained one would fail to match rather than pass unread
impl<'t, 'a> Serializer for &'t mut Text<'a> {
    type Ok = ();
    type Error = Mismatch;
    type SerializeSeq = Elements<'t, 'a>;
    type SerializeTuple = Elements<'t, 'a>;
    type SerializeTupleStruct = Elements<'t, 'a>;
    type SerializeStruct = Fields<'t, 'a>;
    type SerializeTupleVariant = Impossible<(), Mismatch>;
    type SerializeMap = Impossible<(), Mismatch>;
    type SerializeStructVariant = Impossible<(), Mismatch>;

    scalars!(
        serialize_bool: bool,
        serialize_i8: i8,
        serialize_i16: i16,
        serialize_i32: i32,
        serialize_i64: i64,
        serialize_u8: u8,
        serialize_u16: u16,
        serialize_u32: u32,
        serialize_u64: u64
    );

    fn serialize_f32(self, _: f32) -> Matched {
        Err(Mismatch)
    }

    fn serialize_f64(self, _: f64) -> Matched {
        Err(Mismatch)
    }

    fn serialize_char(self, value: char) -> Matched {
        self.serialize_str(value.encode_utf8(&mut [0; 4]))
    }

    fn serialize_str(self, value: &str) -> Matched {
        if self.string()? == value {
            Ok(())
        } else {
            Err(Mismatch)
        }
    }

    fn serialize_bytes(self, _: &[u8]) -> Matched {
        Err(Mismatch)
    }

    fn serialize_none(self) -> Matched {
        self.serialize_unit()
    }

    fn serialize_some<T: Serialize + ?Sized>(self, value: &T) -> Matched {
        value.serialize(self)
    }

    fn serialize_unit(self) -> Matched {
        self.scalar("null")
    }

    fn serialize_unit_struct(self, _: &'static str) -> Matched {
        self.serialize_unit()
    }

    fn serialize_unit_variant(self, _: &'static str, _: u32, variant: &'static str) -> Matched {
        self.serialize_str(variant)
    }

    fn serialize_newtype_struct<T: Serialize + ?Sized>(
        self,
        _: &'static str,
        value: &T,
    ) -> Matched {
        value.serialize(self)
    }

    fn serialize_newtype_variant<T: Serialize + ?Sized>(
        self,
        _: &'static str,
        _: u32,
        _: &'static str,
        _: &T,
    ) -> Matched {
        Err(Mismatch)
    }

    fn serialize_seq(self, _: Option<usize>) -> Matched<Self::SerializeSeq> {
        self.expect(b'[')?;
        Ok(Elements {
            text: self,
            first: true,
        })
    }

    fn serialize_tuple(self, len: usize) -> Matched<Self::SerializeTuple> {
        self.serialize_seq(Some(len))
    }

    fn serialize_tuple_struct(
        self,
        _: &'static str,
        len: usize,
    ) -> Matched<Self::SerializeTupleStruct> {
        self.serialize_seq(Some(len))
    }

    fn serialize_tuple_variant(
        self,
        _: &'static str,
        _: u32,
        _: &'static str,
        _: usize,
    ) -> Matched<Self::SerializeTupleVariant> {
        Err(Mismatch)
    }

    fn serialize_map(self, _: Option<usize>) -> Matched<Self::SerializeMap> {
        Err(Mismatch)
    }

    fn serialize_struct(self, _: &'static str, len: usize) -> Matched<Self::SerializeStruct> {
        Fields::open(self, len)
    }

    fn serialize_struct_variant(
        self,
        _: &'static str,
        _: u32,
        _: &'static str,
        _: usize,
    ) -> Matched<Self::SerializeStructVariant> {
        Err(Mismatch)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde::Serialize;
    use serde_json::Value;
    use std::vec;

    #[derive(Serialize)]
    #[serde(tag = "kind", content = "data", rename_all = "snake_case")]
    enum Tagged {
        Empty,
        Full { count: u64, sign: i64 },
    }

    #[derive(Serialize)]
    struct Shape {
        name: &'static str,
        flags: (bool, Option<u32>),
        #[serde(skip_serializing_if = "Option::is_none")]
        absent: Option<u8>,
        tags: Vec<Tagged>,
        none: Vec<u64>,
    }

    fn shape() -> Shape {
        Shape {
            name: "a\"\\\n/é",
            flags: (true, None),
            absent: None,
            tags: vec![
                Tagged::Empty,
                Tagged::Full {
                    count: 10,
                    sign: -4,
                },
            ],
            none: Vec::new(),
        }
    }

    const CANONICAL: &str = r#"{"name":"a\"\\\n/é","flags":[true,null],"tags":[{"kind":"empty"},{"kind":"full","data":{"count":10,"sign":-4}}],"none":[]}"#;

    #[test]
    fn layout_field_order_and_escapes_are_free() {
        let record = shape();
        assert_eq!(serde_json::to_string(&record).unwrap(), CANONICAL);
        for text in [
            CANONICAL,
            " \n{ \"name\" : \"a\\u0022\\\\\\u000A\\/\\u00e9\" , \"flags\" : [ true , null ] ,\t\
             \"tags\":[ {\"kind\":\"empty\" } , {\"kind\":\"full\",\"data\":{\"count\":10 ,\"sign\":-4}}],\
             \"none\":[ ] }\r\n",
            r#"{"none":[],"tags":[{"kind":"empty"},{"data":{"sign":-4,"count":10},"\u006bind":"full"}],"flags":[true,null],"name":"a\"\\\n/é"}"#,
        ] {
            assert!(spells(text.as_bytes(), &record), "{text}");
            let tree: Value = serde_json::from_str(text).unwrap();
            assert_eq!(tree, serde_json::to_value(&record).unwrap(), "{text}");
        }
    }

    #[test]
    fn every_other_spelling_departs() {
        let record = shape();
        for (from, to) in [
            (r#""flags":[true,null]"#, r#""flags":[true]"#),
            (r#""flags":[true,null]"#, r#""flags":[true,null,null]"#),
            (r#""flags":[true,null]"#, r#""flags":[false,null]"#),
            (r#""flags":[true,null]"#, r#""flags":{"0":true,"1":null}"#),
            (r#""none":[]"#, r#""none":[0]"#),
            (r#""none":[]"#, r#""none":{}"#),
            (r#""none":[]"#, r#""none":[],"none":[]"#),
            (r#""none":[]"#, r#""none":[],"absent":null"#),
            (r#""none":[]"#, r#""none":[],"extra":[{"a":"}"}]"#),
            (r#","none":[]"#, ""),
            (r#"{"name""#, r#"{"extra":{"b":[1,"]"]},"name""#),
            (r#""count":10"#, r#""count":1"#),
            (r#""count":10"#, r#""count":100"#),
            (r#""count":10"#, r#""count":10.0"#),
            (r#""count":10"#, r#""count":1e1"#),
            (r#""count":10"#, r#""count":"10""#),
            (r#""sign":-4"#, r#""sign":4"#),
            (r#"{"kind":"empty"}"#, r#"{"kind":"empty","data":null}"#),
            (r#"{"kind":"empty"}"#, r#"{"kind":0}"#),
            (r#"{"kind":"empty"}"#, r#"["empty"]"#),
            (r#"{"count":10,"sign":-4}"#, "[10,-4]"),
            (r#""kind":"full""#, r#""kind":"empty""#),
            (r#""name":"a"#, r#""name":"b"#),
        ] {
            let text = CANONICAL.replacen(from, to, 1);
            assert_ne!(text, CANONICAL, "{from}");
            assert!(!spells(text.as_bytes(), &record), "{text}");
        }
        assert!(!spells([CANONICAL, "0"].concat().as_bytes(), &record));
        for end in 0..CANONICAL.len() {
            assert!(!spells(&CANONICAL.as_bytes()[..end], &record), "{end}");
        }
    }
}
