use warpspec_metal::sim::Simulator;
use warpspec_metal::{Model, StepRule};

fn launch(model: &Model) {
    let _ = Simulator::new(model, StepRule::Successor);
    let _ = Simulator::open(model, StepRule::Successor);
}

fn main() {}
