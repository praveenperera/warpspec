//! Checks each module file named on the command line and prints one line per file:
//! `file<TAB>accept|reject<TAB>first error`
//!
//! Modules named by EXTENDS and INSTANCE are looked up next to the file, then in the
//! directories of the `TLA_LIBRARY` environment variable (colon-separated), as SANY's
//! `-DTLA-Library` does. With `CHECK_DUMP` set, each accepted file's line is followed by its
//! normalized graph dump, one entry per line; with `CHECK_ALL` set, each rejected file's
//! line is followed by every error, one per line

use std::env;
use std::path::{Path, PathBuf};

use warpspec_syntax::{Library, check_file};

fn main() {
    let dirs: Vec<PathBuf> = env::var("TLA_LIBRARY")
        .map(|v| {
            v.split(':')
                .filter(|d| !d.is_empty())
                .map(PathBuf::from)
                .collect()
        })
        .unwrap_or_default();
    let library = Library::new(dirs);
    let with_dump = env::var_os("CHECK_DUMP").is_some();
    let with_all = env::var_os("CHECK_ALL").is_some();
    for file in env::args().skip(1) {
        let checked = check_file(Path::new(&file), &library);
        let verdict = if checked.accepted() {
            "accept"
        } else {
            "reject"
        };
        let first = checked
            .errors()
            .first()
            .map(|e| e.to_string().replace(['\n', '\t'], " "))
            .unwrap_or_default();
        println!("{file}\t{verdict}\t{first}");
        if with_all {
            for error in checked.errors() {
                println!("  {}", error.to_string().replace('\n', " "));
            }
        }
        if with_dump {
            for line in checked.dump().unwrap_or_default() {
                println!("{line}");
            }
        }
    }
}
