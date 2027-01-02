WORKING
Mode:       1 permissionMode:auto

Continues the earlier session from `a5eec8c6a`. That commit now builds and runs.
Setup: clone, fetch and push work, stable Rust 1.100.1, TLC built from `faafd1753` and v0.4.0 run, 60 GB free.
Of the 15 rows, 14 give TLC's exit, counts and trace on `jit`, `interp`, `auto`, `--compact` and `--spill`. `CdotAssigned` still stops on `jit`: the value inference walked a composition that TLC tests as a Boolean. Its fix is being built.

The handover text below is the earlier session's.


# Action composition (`A \cdot B`) on the compiled backends

Written for a session with no memory of this one. Base of the branch: `7e32ce302`.

## Where it stands
The new lowering is written and type-checks, but **it has never been built into a binary or run**. No row is shown fixed yet, no test was run, changed or added, and no doc was updated.

| Commit on `cloud/jit-composition` | State |
| --- | --- |
| `a5eec8c6a` "WIP: lower composition in any action, untested" | The only commit. `cargo check --locked -p warpspec-gen` (library only) gave no error and no warning in 20 s, after `cargo fmt --all`. Its unit tests were not compiled. |

It covers several rules in one commit, where the brief asks for small commits with one rule each. Force-pushing is forbidden, so it stays; split the work that follows.

## What the commit does (all under `crates/gen/src/pipeline/`)
- `specialize.rs`: the state a step starts from is now part of the walk state, `St::before`: `Before::Stored`, or `Before::Walked { id, state }` for what one path of A assigned (slots may be unassigned). The ambient `Spec.intermediate` is deleted. New `St::new`, `St::detached`, `Before::detached` (a copy for a search of its own, which keeps values, forms and id and marks lazily assigned unions as observed). New flag `St::entered`.
- New `Mode::Collect`: A walked for an `ENABLED` or a Boolean composition. It follows Next's walk rules, but keeps the form of each assigned value as `Mode::Witness` does (`Mode::keeps_forms`).
- `specialize/action.rs`: `Cont::From` is deleted and `Cont::Test` added. `Cont::ending` now goes through `Changed`, `Unchanged` and `ForallTail`. One helper, `composed`, serves `compose` (Next, ENABLED) and `composed_value` (Boolean). `from_walked` starts B, and `carried` is the one place for "the value v has in the state this step starts from" (used by `UNCHANGED` and by the seed of A). The refusals for subscripts, kept function actions, function actions, dynamic universals and `UNCHANGED` of an expression on an intermediate state are gone.
- `specialize/value.rs`: `Compose` as a value calls `composed_value`.
- `specialize/value/names.rs`: unprimed reads come from `St::before`; an unassigned one is TLC's undefined-identifier error. `enabled` takes the state to start from. Kept names carry the id of `before` in their key (`specialize/env.rs`).
- `analysis/forms.rs`, `analysis/forms/scope.rs`: `FormScope::walked` answers form questions about unprimed variables of a walked state. Such a state is never treated as fingerprinted, and frozen Init expressions are not used for it.
- `analysis.rs`: `Compose` is a walk in `EnumerateNext` too, and the refusal "action composition with checks on the outer step" is deleted. Constraints and properties are judged on a state built with `Before::Stored`. The refusal of any effect in a check that composes ("effects during action composition") is unchanged.
- `specialize/guard.rs`, `sets/stream.rs`, `sets/masks.rs`, `sets/filter.rs`, `roots.rs`, `product.rs`, `undo.rs`: follow the two types above.

## Decisions and reasons
1. **`St::before` owns the source state.** Reads, kept names, forms, `ENABLED`, subscripts and the judged outer step each need it. As an ambient field it leaked into constraints, which is why composition beside an `ACTION_CONSTRAINT` had to be refused.
2. **A separate `Mode::Collect`, not `Next` or `Witness`.** TLC builds A's states with `getNextStates` even inside `enabled` and `eval`, so Next's rules apply. `Next` assignments count as facts of the variable, and A inside a property is not part of that analysis, so its values must carry their own forms.
3. **`St::entered`.** TLC tests an action as a Boolean once every variable is assigned only for conjuncts taken from its list. An action reached directly is walked. Under `ENABLED`, A can start with every variable assigned, so the flag is set only then and cleared when a conjunct is taken.
4. **A is walked again instead of stored.** TLC collects all of A's states before it looks at the first. The existing `Collect` pass runs first when A can raise on more than one path, then `Count` for the outermost composition of Next, then the real walk. This is the old scheme, now shared.
5. **Still refused, as before:** composition inside Init, a CONSTRAINT or a prime; composition in the body of a universal over a set known only at run time when Next walks it; more intermediate states than `MAX_UNROLL`, or a number not known statically. v0.4.0 also refused composition in Init and some universals. The static limit was not compared with v0.4.0 (see Open problems).
6. **`UNCHANGED x` where A left `x` unassigned and the outer step already assigned it** is refused, because TLC fails there with a null pointer. This is from reading the source; no TLC run shows it yet, and the project owner decides on refusals.

## TLC's rules, read from `Tool.java` at `faafd1753`
- **Next:** A starts towards `s0.copyWith(s1)`: variables already assigned hold their value in s0, the others are unassigned. A is walked with the conjuncts that follow the composition. All its states are collected, and their number is added to "generated" only when the worker itself is the receiver, so nested and later compositions add nothing. Then B is walked from each state towards s1, again with those conjuncts. The successor is reported with s0 as its predecessor, so constraints and properties see the original step.
- **Boolean:** A starts towards an empty state, without following conjuncts. B is evaluated on (t, s1) for each t, and the first true one ends it. A B that is not a Boolean is a ClassCastException.
- **ENABLED:** A starts towards `s0.copyWith(s1)` without following conjuncts. `enabled(B, conjuncts, t, s1)` runs for each t, and the first witness wins, so conjuncts and the `<<A>>_v` comparison after B read t.
- Reading a variable t leaves unassigned is TLC's undefined-identifier error. `UNCHANGED x` with x unassigned on both sides leaves it unassigned.
- TLC's kept lazy values are tied to the states they were computed in, so one computed at s0 is not reused at t.

## Things the code does not show
- Errors of the module-override kind inside a composition of Next get their own site cause (`composed_since`, `SiteCause::ComposedModule`). Only the Next walk calls it. Whether a composition under `ENABLED` or as a Boolean inside Next needs it is unknown.
- `specs/regress` rows need TLC's `-Dtlc2.tool.impl.Tool.cdot=true`.
- `cloud/data` has no `jit-composition.tsv`, so there are no listed v0.4.0 tests for this task.
- `11fcf713` on `cloud/enabled-in-instances` ("Answer ENABLED between two composed actions") changes only the interpreter and answers none of the rows here.
- `Mode::Witness` states have extra slots for instance substitutions (`program.fresh`); a `Collect` state has only the variables. `ENABLED` of a composition inside an instance is therefore a neighbour to test.
- v0.4.0's lowering: `git show v0.4.0:crates/gen/src/act.rs`, `enumerate_cdot`, about lines 1184-1290 and 1648-1790.

## Rows, before the change
Run with the binary of the base commit. `jit`, `--compact` and `--spill` stopped (exit 1) on all 15 rows; `interp` and `auto` gave the expected exit on all 15. Counts and traces were not compared, and neither TLC nor v0.4.0 was run on any row. The expected column is from the brief.

| Spec / config in `specs/regress/` | Expected exit, generated/distinct |
| --- | --- |
| CdotAFail / CdotAFailEnabled | 75, 1/1 |
| CdotPrimeLate / CdotPrimeLateEnabled | 75, 1/1 |
| CdotState / CdotStateEnabled | 0, 5/2 |
| LiveCdotFair / LiveCdotFair | 13, 3/2 |
| LiveCdotFair / LiveCdotFairOn | 0, 3/3 |
| LiveCdotFair / LiveCdotFairOnBad | 13, 3/3 |
| CdotAFail / CdotAFailProp | 255, 2/2 |
| CdotAssigned / CdotAssigned | 12, 2/2 |
| CdotNested / CdotNested | 13, 2/2 |
| CdotNested / CdotNestedConstraint | 12, 3/2 |
| LivePureOrderCdot / LivePureOrderCdot | 13, 2/2 |
| AcCdot / AcCdot | 0, 3/2 |
| AcCdotMemo / AcCdotMemo | 0, 3/2 |
| CdotPruned / CdotPruned | 0, 3/1 |
| CdotPruned / CdotPrunedBad | 13, 3/1 |

## Checks
| Check | Result |
| --- | --- |
| Clone, fetch, push to both branches | work |
| Toolchain | stable Rust 1.100.1, preinstalled |
| TLC built from `faafd1753` (Java 21, ant 1.10.15) and the pinned CommunityModules jar | built, jar checksum good |
| v0.4.0 release binary | checksum good, runs |
| Free disk | 59 GB |
| `cargo check --locked -p warpspec --tests`, base commit | passed, 1m20.6s |
| Dev build of `warpspec`, base commit | passed, 1m3.5s |
| `cargo check --locked -p warpspec-gen`, `a5eec8c6a` | passed, no warnings, 20 s |

Not run: every test, clippy for the workspace and for `xtask`, `cargo fmt --all -- --check`, `cargo xtask check-arch`, `cargo xtask check-internal-ids`, `soundness_audit composition`, TLC and v0.4.0 on any spec, compile time and peak memory on corpus models, and every check on PTX.

## Remaining steps, in order
1. Set up the machine with the scripts below, build `warpspec`, and run the 15 rows on `jit`, `interp`, `auto`, `compact` and `spill`. Fix what fails.
2. Compile and run the `warpspec-gen` unit tests, in particular `specialize/env.rs`, whose `St` and `NamedKey` literals were edited by script.
3. Run TLC and v0.4.0 on the rows and compare exit, generated, distinct, depth, property or error, trace and prints. `run.py` does not yet print the counts of a passing run (they are under `stats`) or the lasso.
4. Write neighbours and compare them the same way: operands swapped, members reordered, compositions nested on either side, one level deeper in a tuple, record, set and function, partially assigned intermediate states, a complete seed under `ENABLED`, fairness, `SYMMETRY`, `VIEW`, and a composition under `ENABLED` in an instance.
5. Restore expectations of answers that v0.4.0 gave:
   - `crates/gen/tests/perf_cdot_mccrdt.rs`, `declines_effects_and_non_generating_contexts`: the `ENABLED`, `ACTION_CONSTRAINT Step`, `PROPERTY Safe` and `PROPERTY Joined` cases should answer. The two `PrintT` cases stay for the branch that restores compiled prints.
   - `crates/gen/tests/pipeline_parity.rs`, about line 380, `a_composition_in_a_property_alone_leaves_its_steps_checked`: `ComposedStepChecked` should compile.
   - `tests/check.rs`, about lines 3855-4165: take the Cdot names out of the lists of specs that do not compile.
   - Also read `tests/soundness_audit/composition.rs`, `tests/tlc_ints.rs` and `tests/parallel_cdot_count_parity.rs`.
6. Add tests for each rule, here and in `tests/soundness_audit/composition.rs`, and show each failing without the fix.
7. Check through `gen`, without a GPU, that direct PTX accepts `AcCdot` and `AcCdotMemo`. See `crates/ptx/tests/support/packed.rs` and `crates/ptx/src/tests/trace_sim.rs` (`cdot_sites`).
8. Update `docs/architecture.md` lines 897-899, `docs/cli.md` line 207 and `CHANGELOG.md` near line 27 where they are now wrong.
9. Compare compile time and peak memory with the base on corpus models that run here.
10. Run the full list under "Not run", with long suites in parts of at most 20 minutes, then write what `results/release-inventory.json` needs (not worked out yet; the file itself must not be edited) and the `DONE` line.

## Open problems
- v0.4.0 may have answered a composition whose A has an `\E` over a set known only at run time. The static limit (`intermediate_bound`) still refuses it. Test v0.4.0 first, then see whether the limit can go.
- Since a walked state no longer counts as fingerprinted, B may refuse some function or set forms in Next that it accepted before. Existing composition tests will show it.
- Exit class of errors in compositions under `ENABLED` and as Booleans inside Next, and of a B that is not a Boolean, still has to be compared with TLC.
- Three more specs print or write registers inside a composition. They wait for the branch that restores compiled prints, as the brief says.

## Messages after the brief
No further task and no answer. The only message was this one, sent by a scheduled task:

> This session has to continue in a new one that runs without approval prompts. Nothing is wrong with your work. Please do only this now:
> 1. Start nothing new. Let a check that is already running finish only if it needs less than 5 more minutes, otherwise stop it.
> 2. Commit work in progress and push it to your cloud/ branch, even if it does not build (say so in the commit subject).
> 3. Rewrite REPORT.md on your report branch for a reader who has none of this session's memory: what is done with commits, what is in progress and its exact state, every decision with its reason, what you learned that the code does not show, every check with its result and which are still to run, each remaining step in order, and the full text of every task or answer you were given by message after the brief. If all your work is really finished and checked, its first line is the usual DONE line. Otherwise its first line is: HANDOVER: full commit SHA of your cloud/ branch.
> 4. Push the report last. After that push nothing more and do nothing more, whatever message arrives: another session then writes to this branch.

## Helper scripts
They lived in `/opt/ws`, outside the checkout, and are gone with this machine. Commits need the author and committer of `git log -1` set through `GIT_AUTHOR_*` and `GIT_COMMITTER_*`, since the git config here names someone else.

### `env.sh`
```
export CARGO_PROFILE_DEV_DEBUG=0 CARGO_INCREMENTAL=0 CARGO_BUILD_JOBS=4 RUST_TEST_THREADS=3 CUDA_VISIBLE_DEVICES= WARPSPEC_NO_GPU=1
```

### `setup_tlc.sh`
```
set -ex
cd /opt/ws
curl -fsSL --retry 3 -o ant.tar.gz https://archive.apache.org/dist/ant/binaries/apache-ant-1.10.15-bin.tar.gz
echo "d78427aff207592c024ff1552dc04f7b57065a195c42d398fcffe7a0145e8d00cd46786f5aa52e77ab0fdf81334f065eb8011eecd2b48f7228e97ff4cb20d16c  ant.tar.gz" | sha512sum -c -
tar -xzf ant.tar.gz -C ant
git init -q tlc
git -C tlc fetch -q --depth 1 https://github.com/tlaplus/tlaplus.git faafd1753ce53f89ea378419a697cfd2c905f3b7
git -C tlc checkout -q FETCH_HEAD
t=/opt/ws/tlc/tlatools/org.lamport.tlatools
ant/apache-ant-1.10.15/bin/ant -q -f $t/customBuild.xml -Dgit.revision=faafd1753ce53f89ea378419a697cfd2c905f3b7 -Dgit.shortRevision=faafd17 compile compile-test dist
mkdir -p /home/user/warpspec/tools
cp $t/dist/tla2tools.jar /home/user/warpspec/tools/
curl -fsSL --retry 3 -o cm.jar https://github.com/tlaplus/CommunityModules/releases/download/202612012002/CommunityModules-deps-202612012002.jar
echo "8271a0f6aeba89b4491c597a19ddf9c08e38405455d767af622d887892f4d71d  cm.jar" | sha256sum -c -
cp cm.jar /home/user/warpspec/tools/CommunityModules-deps.jar
```

### `setup_v040.sh`
```
set -ex
cd /opt/ws/v040
for n in warpspec-v0.4.0-x86_64-unknown-linux-gnu.tar.gz SHA256SUMS.txt; do
curl -fsSL --retry 3 -o $n https://github.com/praveenperera/warpspec/releases/download/v0.4.0/$n || gh release download v0.4.0 -R praveenperera/warpspec -p $n || gh api -H 'Accept: application/octet-stream' repos/praveenperera/warpspec/releases/assets/$( [ $n = SHA256SUMS.txt ] && echo 867495148 || echo 867494914) > $n
done
sha256sum -c --ignore-missing SHA256SUMS.txt
tar xzf *.gz; ls -R
```

### `run.py`
```
#!/usr/bin/env python3
"""usage: run.py BINARY ROWS.tsv SPECDIR [modes] : summary of each row and mode, run in parallel"""
import sys,subprocess,json,os,tempfile
from concurrent.futures import ThreadPoolExecutor
binp,rows,d=sys.argv[1:4]
modes=(sys.argv[4].split(',') if len(sys.argv)>4 else ['jit','interp','auto','compact','spill'])
def args(m,tmp):
    base=['--cpu','--threads','1']
    return {'jit':base+['--cpu-backend','jit'],'interp':base+['--cpu-backend','interp'],'auto':base,
     'compact':base+['--compact','64'],'spill':base+['--compact','64','--spill',tmp,'--spill-ram','0']}[m]
def one(job):
    spec,cfg,m=job
    with tempfile.TemporaryDirectory() as tmp:
        try:
            p=subprocess.run([binp,'check',f'{d}/{spec}.tla',f'{d}/{cfg}.cfg','--json']+args(m,tmp),capture_output=True,text=True,timeout=100,env=dict(os.environ,WARPSPEC_NO_GPU='1',CUDA_VISIBLE_DEVICES=''))
        except subprocess.TimeoutExpired: return job,'TIMEOUT'
    try: v=json.loads(p.stdout)
    except Exception: return job,f'exit {p.returncode} nojson {p.stderr[-300:]}'
    s=v.get('stopped_bfs') or v
    err=v.get('error') or {}
    vio=v.get('violation') or {}
    t=v.get('trace')
    tr=None if t is None else ' '.join(json.dumps(x.get('vars'),separators=(',',':')) if 'vars' in x else str(x)[:60] for x in (t if isinstance(t,list) else [t]))
    lasso=v.get('lasso') or v.get('loop') or ''
    why=''
    if v.get('result') in ('stopped','unsupported') or p.returncode==1: why=json.dumps(v)[:400]
    return job,f"{p.returncode} {v.get('result')} g={s.get('generated')} d={s.get('distinct')} dep={s.get('depth')} {err.get('kind','')} {vio.get('name') or ''} tr={tr} {lasso} pr={v.get('prints')} {why}"
jobs=[(*l.rstrip('\n').split('\t')[:2],m) for l in open(rows) if l.strip() for m in modes]
with ThreadPoolExecutor(4) as ex: res=dict(ex.map(one,jobs))
seen={}
for s,c,m in jobs: seen.setdefault((s,c),{}).setdefault(res[(s,c,m)],[]).append(m)
for (s,c),r in seen.items():
    print(f'{s} {c}')
    for out,ms in r.items(): print(f'   [{",".join(ms)}] {out}')
```

`setup_tlc.sh` needs `/opt/ws/ant`, and `setup_v040.sh` needs `/opt/ws/v040`, to exist. `rows.tsv` for `run.py` is the row table above as spec, tab, config.
