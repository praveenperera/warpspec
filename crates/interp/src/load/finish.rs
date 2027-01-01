//! Consuming stage chain that finishes loading a spec into a [`Program`]:
//! `index -> resolve -> check -> schedule -> finalize`

mod checks;
mod finalizers;
mod index;
mod placement;
mod resolve;
mod schedule;
mod sharing;

use std::collections::HashSet;

use warpspec_syntax::cfg::Config;

use super::{L, LoadMode, Loader, Options, Program, bindings};

impl<'a> Loader<'a> {
    pub(super) fn finish(
        self,
        cfg: &Config,
        opts: &Options,
        mode: LoadMode,
        fresh: &HashSet<String>,
        bindings: &bindings::Bindings<'_>,
    ) -> L<Program> {
        self.index(bindings)?
            .resolve(fresh)?
            .check(cfg, opts, mode)?
            .schedule(cfg, opts)?
            .finalize(cfg, opts, mode, bindings)
    }
}
