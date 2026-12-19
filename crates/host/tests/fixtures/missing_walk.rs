//! Two distinct roots force the ordered search to prepare a parallel batch
#[path = "../../../../model/gen/trace_widedead.rs"]
mod roots;
pub use roots::*;

pub mod trace {
    pub use super::roots::trace::*;
    pub const FAMILY: bool = true;
}
