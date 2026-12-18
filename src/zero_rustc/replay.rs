//! Compare the packed path with the interpreter before ALIAS changes the displayed values
use super::{End, Found, error};
use warpspec_interp::{Report, Stop};
use warpspec_lir::{
    VerifiedModule,
    interp::{Error, Interp, Sink, Value},
    ir::{Int, VisitOp},
    pruned::Decoder,
    traced::{Event, TraceWalk},
};
use warpspec_trace::Layout;

#[derive(Default)]
struct Pruned(Option<(u32, u32, Vec<u64>)>);
impl Sink for Pruned {
    fn generated(&mut self) {
        unreachable!("trace walk")
    }
    fn emit(&mut self, _: Value) {
        unreachable!("trace walk")
    }
    fn overflow(&mut self) {
        unreachable!("trace walk")
    }
    fn pruned(&mut self, _: u32) {
        unreachable!("trace walk")
    }
    fn trace(&mut self, ev: Event<'_>) -> Result<bool, Error> {
        if let Event::Pruned { slot, code, cursor } = ev {
            self.0 = Some((slot, code, cursor.to_vec()));
            return Ok(true);
        }
        Ok(false)
    }
}

impl Found {
    pub fn check_path(&self, m: &VerifiedModule, layout: &Layout, r: &Report) -> Result<(), Stop> {
        let mismatch = || error("compiled trace disagrees with interpreter replay");
        let rows = r
            .trace
            .as_ref()
            .and_then(|t| t.json["trace"].as_array())
            .ok_or_else(mismatch)?;
        let pruned = matches!(self.end, End::Pruned(_));
        if rows.len() != self.path.len() + usize::from(pruned) {
            return Err(mismatch());
        }
        for (s, row) in self.path.iter().zip(rows) {
            for (name, v) in layout.decode(s) {
                if row["vars"][name] != v.to_json() {
                    return Err(mismatch());
                }
            }
        }
        if let End::Pruned(expected) = self.end {
            let parent = self.path.last().ok_or_else(mismatch)?;
            let mut sink = Pruned::default();
            let state = Value::Array(
                parent
                    .iter()
                    .map(|w| Value::int(Int::U64, i128::from(*w)))
                    .collect(),
            );
            Interp::new(m)
                .map_err(error)?
                .call(TraceWalk::Full.name(), &mut [state], Some(&mut sink))
                .map_err(error)?;
            let (slot, code, cursor) = sink.0.ok_or_else(mismatch)?;
            let row = rows.last().ok_or_else(mismatch)?;
            if expected != code || row["pruned"] != true {
                return Err(mismatch());
            }
            let decoder = Decoder::new(m).map_err(error)?;
            for (i, name) in layout.var_names().enumerate() {
                let ops = decoder
                    .successor_var(parent, slot, &cursor, i)
                    .map_err(error)?;
                let matches = match ops.as_slice() {
                    [VisitOp::Int(n)] => row["vars"][name] == *n,
                    [VisitOp::Bool(b)] => row["vars"][name] == *b,
                    _ => false,
                };
                if !matches {
                    return Err(mismatch());
                }
            }
        }
        Ok(())
    }
}
