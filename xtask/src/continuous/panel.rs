use std::collections::BTreeMap;
use std::fs;
use std::path::{Component, Path, PathBuf};
use std::time::Duration;

use color_eyre::eyre::{Result, bail, ensure, eyre};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

use super::Options;
use crate::bench::cli::SearchTotals;
use crate::bench::cli::completion::{Expected, Probe};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Manifest {
    anchors: Vec<String>,
    rotation: Rotation,
    scaling: Scaling,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Rotation {
    models: PathBuf,
    oracle: PathBuf,
    holdouts: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Scaling {
    invariants: Vec<u32>,
    depth: Vec<u32>,
    words: Vec<u32>,
    packing: Vec<u32>,
    keys: Vec<u32>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Holdouts {
    cases: Vec<Holdout>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Holdout {
    spec: PathBuf,
    cfg: PathBuf,
    oracle: Expected,
}

#[derive(Debug, Clone, Copy, Serialize, PartialEq, Eq, PartialOrd, Ord)]
pub enum Family {
    Invariants,
    Depth,
    Words,
    Packing,
    Keys,
}

#[derive(Debug, Clone, Copy, Serialize, PartialEq, Eq)]
pub enum Pool {
    Anchor,
    Scaling(Family, u32),
    Examples,
    Holdout,
}

#[derive(Debug, Serialize)]
pub struct Case {
    pub id: String,
    pub pool: Pool,
    pub spec: PathBuf,
    pub cfg: PathBuf,
    pub oracle: Expected,
}

impl Case {
    /// How to run the case. Traces stay out, since a changed tie break is no regression
    pub fn probe<'a>(&'a self, bin: &'a Path, limit: Duration) -> Probe<'a> {
        Probe {
            bin,
            spec: &self.spec,
            cfg: &self.cfg,
            limit,
            flags: &["--no-trace"],
        }
    }

    pub fn closure(&self) -> Result<String> {
        let mut digest = Sha256::new();
        digest.update(serde_json::to_vec(&(
            &self.id,
            self.spec.file_name(),
            &self.oracle,
        ))?);
        let dir = self
            .spec
            .parent()
            .ok_or_else(|| eyre!("missing module directory"))?;
        let mut sources = fs::read_dir(dir)?
            .map(|e| e.map(|e| e.path()))
            .collect::<std::io::Result<Vec<_>>>()?;
        sources.retain(|p| p.extension().is_some_and(|ext| ext == "tla"));
        ensure!(
            sources.contains(&self.spec),
            "missing module {}",
            self.spec.display()
        );
        sources.sort();
        sources.push(self.cfg.clone());
        for path in sources {
            let data = fs::read(&path)?;
            digest.update(serde_json::to_vec(&path.file_name())?);
            digest.update((data.len() as u64).to_be_bytes());
            digest.update(data);
        }
        Ok(format!("{:x}", digest.finalize()))
    }
}

fn examples(rotation: &Rotation, root: &Path) -> Result<BTreeMap<String, Case>> {
    let mut oracle = BTreeMap::new();
    let tsv = fs::read_to_string(&rotation.oracle)?;
    let mut lines = tsv.lines();
    ensure!(
        lines.next() == Some("cfg\tdistinct\ttotal\tdepth\truntime\tresult\tworkers"),
        "invalid oracle header"
    );
    for line in lines {
        let fields: Vec<_> = line.split('\t').collect();
        let [cfg, d, g, h, _, result, "1"] = fields.as_slice() else {
            bail!("bad oracle row {line}")
        };
        let value = match (*result, *d, *g, *h) {
            ("success", d, g, h) => Expected::Success(SearchTotals {
                generated: g.parse()?,
                distinct: d.parse()?,
                depth: h.parse()?,
            }),
            ("safety failure", "", "", "") => Expected::Safety,
            ("liveness failure", "", "", "") => Expected::Liveness,
            ("variable success", "", "", "") => Expected::VariableSuccess,
            ("timeout", "", "", "") => Expected::Timeout,
            _ => bail!("bad oracle result {line}"),
        };
        ensure!(
            oracle.insert(*cfg, value).is_none(),
            "duplicate oracle {cfg}"
        );
    }
    let mut cases = BTreeMap::new();
    let models = fs::read_to_string(&rotation.models)?;
    ensure!(
        models.starts_with("spec\tcfg\tmode\t"),
        "invalid inventory header"
    );
    for line in models.lines().skip(1) {
        let mut fields = line.split('\t');
        let (Some(spec), Some(cfg), Some(mode)) = (fields.next(), fields.next(), fields.next())
        else {
            bail!("bad model row {line}")
        };
        match mode {
            "exhaustive search" => (),
            "symbolic" | "simulate" | "generate" => continue,
            _ => bail!("unexpected mode {mode}"),
        }
        let oracle = oracle
            .remove(cfg)
            .ok_or_else(|| eyre!("missing oracle or duplicate model {cfg}"))?;
        cases.insert(
            cfg.into(),
            Case {
                id: cfg.into(),
                pool: Pool::Examples,
                spec: root.join(spec),
                cfg: root.join(cfg),
                oracle,
            },
        );
    }
    ensure!(
        oracle.is_empty() && !cases.is_empty(),
        "inventory and oracle disagree"
    );
    Ok(cases)
}

fn holdouts(root: &Path, manifest: &str) -> Result<Vec<Case>> {
    let holdouts: Holdouts = toml::from_str(&fs::read_to_string(root.join(manifest))?)?;
    let mut cases = BTreeMap::new();
    for Holdout { spec, cfg, oracle } in holdouts.cases {
        for path in [&spec, &cfg] {
            ensure!(
                path.components().all(|c| matches!(c, Component::Normal(_)))
                    && !path.as_os_str().is_empty(),
                "expected relative holdout path"
            );
        }
        let id = format!("holdout/{}", cfg.display());
        ensure!(
            cases
                .insert(
                    id.clone(),
                    Case {
                        id,
                        pool: Pool::Holdout,
                        spec: root.join(spec),
                        cfg: root.join(cfg),
                        oracle
                    }
                )
                .is_none(),
            "duplicate holdout"
        );
    }
    ensure!(!cases.is_empty(), "empty holdout manifest");
    Ok(cases.into_values().collect())
}

pub struct Plan {
    pub selected: Vec<Case>,
    pub skipped: Vec<String>,
}

fn rotate(cases: &mut [Case], seed: &str, size: usize) {
    if cases.is_empty() {
        return;
    }
    cases.sort_by_cached_key(|c| Sha256::digest(c.id.as_bytes()));
    let index = seed.parse::<u64>().unwrap_or_else(|_| {
        u64::from_be_bytes(Sha256::digest(seed.as_bytes())[..8].try_into().unwrap())
    });
    let offset = (u128::from(index) * size as u128 % cases.len() as u128) as usize;
    cases.rotate_left(offset);
}

pub fn plan(opts: &Options) -> Result<Plan> {
    let Manifest {
        anchors,
        rotation,
        scaling,
    } = toml::from_str(&fs::read_to_string("specs/continuous/manifest.toml")?)?;
    let mut inventory = examples(&rotation, &opts.examples_dir)?;
    let mut selected = Vec::new();
    for id in anchors {
        let mut case = inventory
            .remove(&id)
            .ok_or_else(|| eyre!("unknown or duplicate anchor {id}"))?;
        case.pool = Pool::Anchor;
        selected.push(case);
    }
    for (family, points) in [
        (Family::Invariants, scaling.invariants),
        (Family::Depth, scaling.depth),
        (Family::Words, scaling.words),
        (Family::Packing, scaling.packing),
        (Family::Keys, scaling.keys),
    ] {
        ensure!(
            points.len() >= 2 && points[0] > 0 && points.is_sorted_by(|a, b| a < b),
            "invalid {family:?} curve"
        );
        for x in points {
            let distinct = match family {
                Family::Invariants => 8192,
                Family::Depth => u64::from(x),
                Family::Words | Family::Packing | Family::Keys => 2,
            };
            let id = format!("scaling/{family:?}{x}.cfg");
            selected.push(Case {
                pool: Pool::Scaling(family, x),
                spec: format!("specs/continuous/scaling/{family:?}.tla").into(),
                cfg: Path::new("specs/continuous").join(&id),
                id,
                oracle: Expected::Success(SearchTotals {
                    generated: distinct + 1,
                    distinct,
                    depth: distinct,
                }),
            });
        }
    }
    let mut cases: Vec<_> = inventory.into_values().collect();
    let mut extra = match &opts.holdouts_dir {
        Some(dir) => holdouts(dir, &rotation.holdouts)?,
        None => Vec::new(),
    };
    let n = opts.slice_size;
    let external = n
        .min(extra.len())
        .min(n.div_ceil(4))
        .max(n.saturating_sub(cases.len()).min(extra.len()));
    rotate(&mut extra, &opts.rotation_seed, external);
    rotate(&mut cases, &opts.rotation_seed, n - external);
    let mut skipped = vec![];
    for (mut pool, count) in [(extra, external), (cases, n - external)] {
        selected.extend(pool.drain(..count.min(pool.len())));
        skipped.extend(pool.into_iter().map(|c| c.id));
    }
    Ok(Plan { selected, skipped })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn successive_windows_cover_the_exhaustive_inventory() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
        let mut manifest: Manifest =
            toml::from_str(include_str!("../../../specs/continuous/manifest.toml")).unwrap();
        manifest.rotation.models = root.join(manifest.rotation.models);
        manifest.rotation.oracle = root.join(manifest.rotation.oracle);
        let mut all = examples(&manifest.rotation, root).unwrap();
        assert_eq!(all.len(), 191);
        for id in manifest.anchors {
            all.remove(&id).unwrap();
        }
        let mut pool: Vec<_> = all.into_values().collect();
        let mut seen = std::collections::BTreeSet::new();
        for i in 0..8 {
            rotate(&mut pool, &i.to_string(), 24);
            for case in &pool[..24] {
                seen.insert(case.id.clone());
            }
        }
        assert_eq!(seen.len(), 187);
        rotate(&mut pool, "2026-12-31", 24);
        let first = pool[0].id.clone();
        rotate(&mut pool, "2026-12-31", 24);
        assert_eq!(pool[0].id, first);
    }

    #[test]
    fn external_manifest_and_module_closure() {
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path();
        fs::write(
            root.join("manifest.toml"),
            r#"
            [[cases]]
            spec="Main.tla"
            cfg="Case.cfg"
            oracle.success={generated=2,distinct=1,depth=1}
        "#,
        )
        .unwrap();
        fs::write(
            root.join("Main.tla"),
            "---- MODULE Main ----\nEXTENDS Helper\n====",
        )
        .unwrap();
        fs::write(root.join("Case.cfg"), "INIT Init").unwrap();
        let case = holdouts(root, "manifest.toml").unwrap().remove(0);
        assert_eq!(case.id, "holdout/Case.cfg");
        let initial = case.closure().unwrap();
        fs::write(root.join("Helper.tla"), "---- MODULE Helper ----\n====").unwrap();
        let changed = case.closure().unwrap();
        assert_ne!(initial, changed);
        fs::write(root.join("Case.cfg"), "INIT Other").unwrap();
        assert_ne!(changed, case.closure().unwrap());
    }
}
