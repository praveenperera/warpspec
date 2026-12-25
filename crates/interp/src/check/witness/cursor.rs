//! Where a run stands in the claim it confirms

use warpspec_abi::wire::claim;

use crate::error::R;

use crate::check::witness::WitnessMismatch;

/// A continued search verifies each row, not only the terminal witness
#[derive(Default)]
pub(in crate::check) struct ContinueCursor {
    pub(in crate::check) rows: usize,
    pub(in crate::check) events: usize,
}

#[derive(Default)]
pub(crate) struct Cursor(pub(super) Option<(u64, u64)>);

impl Cursor {
    pub(crate) fn advance(&mut self, split: u64) -> R<u64> {
        let n = match self.0 {
            Some((previous, next)) if previous == split => next,
            Some((previous, _)) if previous > split => {
                return Err(WitnessMismatch::ActionSplitOrder { previous, split }.into_fault());
            }
            _ => 0,
        };
        let next = n
            .checked_add(1)
            .ok_or_else(|| WitnessMismatch::EmissionCounterOverflow { split }.into_fault())?;
        self.0 = Some((split, next));
        Ok(n)
    }

    pub(in crate::check) fn matches(&mut self, split: u64, o: &claim::Occurrence) -> R<bool> {
        let n = self.advance(split)?;
        Ok(split == u64::from(o.action) && n == o.emission)
    }

    /// Advances the cursor for `split` and returns the observed emission index if it does not
    /// match `o`
    pub(in crate::check) fn match_or_emission(
        &mut self,
        split: u64,
        o: &claim::Occurrence,
    ) -> R<Result<(), u64>> {
        let n = self.advance(split)?;
        if split == u64::from(o.action) && n == o.emission {
            Ok(Ok(()))
        } else {
            Ok(Err(n))
        }
    }
}
