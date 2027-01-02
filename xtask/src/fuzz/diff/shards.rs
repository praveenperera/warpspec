//! Split one `fuzz diff` campaign into index ranges, and prove the ranges ran its exact cases
//!
//! A case depends only on the template, the campaign seed and its index, so a range run with
//! `--first` and `--count` checks the same cases as the whole campaign. Each range enforces
//! the campaign's coverage thresholds on its own, so ranges that all pass imply the whole
//! campaign would have met its percentages and minimum counts too

use std::collections::BTreeMap;
use std::fs;
use std::num::{NonZeroU32, NonZeroU64};
use std::path::{Path, PathBuf};

use clap::Args;
use color_eyre::eyre::{Context, Result, bail, ensure, eyre};
use serde::Serialize;

use super::Template;
use crate::util;

/// `cargo xtask fuzz diff-plan`
#[derive(Debug, Args)]
pub struct PlanArgs {
    /// Specs in the whole campaign
    #[arg(long)]
    pub count: NonZeroU64,
    /// Ranges to split it into; a campaign with fewer specs gets one range per spec
    #[arg(long)]
    pub shards: NonZeroU32,
}

/// One job's contiguous range, as `fuzz diff --first FIRST --count COUNT` takes it
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub struct Range {
    pub first: u64,
    pub count: NonZeroU64,
}

/// GitHub Actions reads `{"include": [...]}` as a job matrix
#[derive(Debug, PartialEq, Eq, Serialize)]
pub struct Plan {
    pub include: Vec<Range>,
}

/// Splits `0..count` into contiguous ranges whose sizes differ by at most one
pub fn plan(args: &PlanArgs) -> Plan {
    let count = args.count.get();
    let shards = u64::from(args.shards.get()).min(count);
    let (size, larger) = (count / shards, count % shards);
    let mut first = 0;
    let include = (0..shards)
        .filter_map(|i| NonZeroU64::new(size + u64::from(i < larger)))
        .map(|count| {
            let range = Range { first, count };
            first += count.get();
            range
        })
        .collect();
    Plan { include }
}

/// `cargo xtask fuzz diff-cases`
#[derive(Debug, Args)]
pub struct CasesArgs {
    /// Directory whose subdirectories hold each range's `specs.tsv`
    #[arg(long)]
    pub shards_dir: PathBuf,
    /// The campaign's generator
    #[arg(long, value_enum, default_value_t = Template::Random)]
    pub template: Template,
    /// The campaign seed
    #[arg(long)]
    pub seed: u64,
    /// Specs in the whole campaign
    #[arg(long)]
    pub count: NonZeroU64,
    /// Where the campaign's combined `specs.tsv` goes
    #[arg(long)]
    pub out: PathBuf,
}

/// Combines the ranges' `specs.tsv` files in index order. Fails unless together they hold
/// each of the campaign's cases exactly once
pub fn cases(args: &CasesArgs) -> Result<usize> {
    let mut files = Vec::new();
    find_specs(&args.shards_dir, &mut files)?;
    let mut header: Option<String> = None;
    let mut rows: BTreeMap<u64, String> = BTreeMap::new();
    for file in &files {
        let text = fs::read_to_string(file).wrap_err_with(|| format!("read {}", file.display()))?;
        let mut lines = text.lines();
        let head = lines
            .next()
            .ok_or_else(|| eyre!("{} is empty", file.display()))?;
        ensure!(
            header.get_or_insert_with(|| head.into()) == head,
            "{} has different columns",
            file.display()
        );
        for line in lines {
            let (index, seed) =
                case_id(line).ok_or_else(|| eyre!("{}: malformed row {line:?}", file.display()))?;
            ensure!(
                index < args.count.get(),
                "{}: spec {index} is outside the campaign's {} specs",
                file.display(),
                args.count
            );
            let expected = args.template.case_seed(args.seed, index);
            ensure!(
                seed == expected,
                "{}: spec {index} has seed {seed}, campaign {} gives it {expected}",
                file.display(),
                args.seed
            );
            ensure!(
                rows.insert(index, line.into()).is_none(),
                "{}: spec {index} ran in two ranges",
                file.display()
            );
        }
    }
    if let Some(missing) = (0..args.count.get()).find(|i| !rows.contains_key(i)) {
        bail!(
            "spec {missing} is missing: {} of {} specs ran",
            rows.len(),
            args.count
        );
    }
    let count = rows.len();
    let combined: Vec<String> = header.into_iter().chain(rows.into_values()).collect();
    fs::create_dir_all(&args.out)?;
    util::write_lines(&args.out.join("specs.tsv"), &combined)?;
    Ok(count)
}

fn case_id(row: &str) -> Option<(u64, u64)> {
    let mut columns = row.split('\t');
    Some((columns.next()?.parse().ok()?, columns.next()?.parse().ok()?))
}

fn find_specs(dir: &Path, out: &mut Vec<PathBuf>) -> Result<()> {
    for entry in fs::read_dir(dir).wrap_err_with(|| format!("list {}", dir.display()))? {
        let path = entry?.path();
        if path.is_dir() {
            find_specs(&path, out)?;
        } else if path.file_name().is_some_and(|name| name == "specs.tsv") {
            out.push(path);
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn ranges(count: u64, shards: u32) -> Vec<(u64, u64)> {
        plan(&PlanArgs {
            count: NonZeroU64::new(count).unwrap(),
            shards: NonZeroU32::new(shards).unwrap(),
        })
        .include
        .iter()
        .map(|r| (r.first, r.count.get()))
        .collect()
    }

    #[test]
    fn ranges_tile_the_campaign() {
        assert_eq!(ranges(300, 4), [(0, 75), (75, 75), (150, 75), (225, 75)]);
        assert_eq!(ranges(10, 4), [(0, 3), (3, 3), (6, 2), (8, 2)]);
        assert_eq!(ranges(2, 4), [(0, 1), (1, 1)]);
        for (count, shards) in [(1, 1), (7, 3), (300, 7), (1000, 256)] {
            let indexes: Vec<u64> = ranges(count, shards)
                .into_iter()
                .flat_map(|(first, n)| first..first + n)
                .collect();
            assert_eq!(indexes, (0..count).collect::<Vec<_>>());
        }
    }

    #[test]
    fn the_plan_is_a_job_matrix() {
        let plan = plan(&PlanArgs {
            count: NonZeroU64::new(3).unwrap(),
            shards: NonZeroU32::new(2).unwrap(),
        });
        assert_eq!(
            serde_json::to_string(&plan).unwrap(),
            r#"{"include":[{"first":0,"count":2},{"first":2,"count":1}]}"#
        );
    }

    #[test]
    fn only_the_campaigns_exact_cases_combine() {
        let run = |shards: &[&[(u64, u64)]]| {
            let dir = tempfile::tempdir().unwrap();
            for (n, rows) in shards.iter().enumerate() {
                let shard = dir.path().join(format!("shard-{n}"));
                fs::create_dir(&shard).unwrap();
                let mut lines = vec!["index\tspec_seed\tclass".to_string()];
                lines.extend(rows.iter().map(|(i, seed)| format!("{i}\t{seed}\tagree")));
                util::write_lines(&shard.join("specs.tsv"), &lines).unwrap();
            }
            let out = dir.path().join("out");
            cases(&CasesArgs {
                shards_dir: dir.path().into(),
                template: Template::Random,
                seed: 9,
                count: NonZeroU64::new(3).unwrap(),
                out: out.clone(),
            })
            .map(|n| (n, fs::read_to_string(out.join("specs.tsv")).unwrap()))
            .map_err(|e| e.to_string())
        };
        let row = |i| (i, Template::Random.case_seed(9, i));
        let (a, b, c) = (row(0), row(1), row(2));
        let (count, combined) = run(&[&[c], &[a, b]]).unwrap();
        assert_eq!(count, 3);
        assert_eq!(
            combined,
            format!(
                "index\tspec_seed\tclass\n0\t{}\tagree\n1\t{}\tagree\n2\t{}\tagree\n",
                a.1, b.1, c.1
            )
        );
        let error = |shards: &[&[(u64, u64)]]| run(shards).unwrap_err();
        assert!(error(&[&[a, b]]).contains("spec 2 is missing: 2 of 3"));
        assert!(error(&[&[a, b], &[b, c]]).contains("spec 1 ran in two ranges"));
        assert!(error(&[&[a, b, c, row(3)]]).contains("spec 3 is outside"));
        assert!(error(&[&[a, (1, 5), c]]).contains("spec 1 has seed 5"));
        assert!(error(&[]).contains("spec 0 is missing"));
    }
}
