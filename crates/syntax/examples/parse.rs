//! Parses each file given on the command line and reports syntax errors and unreadable files,
//! exiting with status 1 when there are any (a development aid)

use std::fs;
use std::time::Instant;

fn main() {
    let start = Instant::now();
    let mut failed = 0;
    let files: Vec<String> = std::env::args().skip(1).collect();
    for file in &files {
        let src = match fs::read_to_string(file) {
            Ok(src) => src,
            Err(err) => {
                failed += 1;
                println!("{file}\tREAD\t{err}");
                continue;
            }
        };
        if let Err(err) = warpspec_syntax::parse(file, &src) {
            failed += 1;
            println!("{file}\tFAIL\t{err}");
        }
    }
    eprintln!(
        "{} files, {failed} failed, {:?}",
        files.len(),
        start.elapsed()
    );
    if failed > 0 {
        std::process::exit(1);
    }
}
