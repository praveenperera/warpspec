HANDOVER: e6a432aa4bf6e44bd408c54634904c3a028cedc4

# When it matters whether TLC has built a value yet

No row is fixed yet. The time went into setup, measuring, and finding which expression each refusal comes from. There is no `DESIGN.md`; the design idea below is not written up or tried.

## Commits on `cloud/jit-set-forms`
- Base: `7e32ce302792ae7a87953215552dada455f66dd8`
- The commit in the first line, "WIP print compiler refusals, remove before merge": three debug prints, no change of behavior, no fix. With `WSDBG=1` in the environment the compiler prints each `SetVal::Opaque` (`specialize/sets.rs`), each trap site (`specialize/sites.rs`) and each `EXCEPT` with its `FuncKind` (`specialize/value/update.rs`) to stderr. It builds (`cargo build --locked -p warpspec`). It is not formatted, and clippy was not run on it. It must not reach the merge

Nothing else is in progress: no uncommitted file, no running process.

## Machine
- Clone, fetch and push work. The brief's branch names were used, not the `claude/...` branch the session was started on
- rustc 1.100.1 stable, Java 21
- TLC: `tools/tla2tools.jar` built from tlaplus `faafd1753ce53f89ea378419a697cfd2c905f3b7` with ant 1.10.15, as the nightly workflow does (ant took 28 s). `tools/CommunityModules-deps.jar` is the pinned 202612012002 jar. The ant and CommunityModules downloads match the workflow's checksums
- WarpSpec v0.4.0: the release binary runs. Its checksum was not compared with the release's `.sha256`
- `cargo check --locked -p warpspec --tests`: 1m28.7s from an empty target directory, while TLC was being built beside it. Debug build of the binary: 1m11s, then about 26 s after a change in `warpspec-gen`
- Free disk: 56 GB at the last look
- A new container has none of this outside Git: the jars, v0.4.0, the harness below and the builds have to be made again. git `user.name` and `user.email` were set by hand to those of `git log -1`, since the container's default is another identity

## Measured
All 33 rows, exit, generated, distinct, depth, trace and printed lines against TLC, one thread, with the harness below.

| Binary | Backend | Rows that match TLC |
|---|---|---|
| v0.4.0 | `jit` | 30 |
| base `7e32ce30` | `jit` | 0 |
| base `7e32ce30` | `interp` | 30 |
| `cloud/union-lazy-operands` at `d9eaee6d` | `jit` | 2: `MapExceptKey` with `MapExceptKeyInner.cfg`, `IntervalClash` |
| `cloud/jit-comparisons` at `b6fca9a3` | `jit` | 3: `EnumExceptKinds`, `VariantMsgs` with both configs |

TLC's exit and counts were the brief's on every row. Rows that do not match:
- v0.4.0 `jit`: `RuntimeTupleModelKey` (1 generated, TLC 2, as the brief says); `SnapshotFold` with `SnapshotFoldUnfair.cfg` (trace); `member_java_set_nested` (exit 75 is right, the report has no counts and no trace)
- base `interp`: `MapClash` with `MapClashExceptKey.cfg` stops and `RuntimeTupleModelKey` stops; `SnapshotFoldUnfair` differs in the trace only
- The trace difference of `SnapshotFoldUnfair` was not looked into. It may be another valid cycle or the harness, which ignores `lasso_trace`

`auto`, `--compact` and `--spill` were not run on any row.

## Where each refusal comes from
From `WSDBG=1` on the base. The first five groups end in `SetVal::Opaque` with class `Unknown`.

| Row | What the compiler does not know |
|---|---|
| `GuardedCase` | the state variable `s`, `Set(Int)` |
| `RecAccumLoop` | the state variable `s`, `Set(Int)` |
| `InternSym`, both configs | `groups`, a listed set whose members are lazy differences |
| `MemFilter` | the filter's own name `DP`, bound to the value of `P` in `SetVal::Filter` with no source |
| `ListedSeqOps`, `ListedSubSeq*` | the constant `Logs`, a filter over `UNION {[1..n -> Vals] : n \in 0..3}` |
| `LazyStoredFilt` | the state variable `y`, which Init gives a filter over a product |
| `LazyTupCupFiltMem` | a filter over `T[1] \cup T[2]`, `T` a constant tuple of products |
| `ExceptNullableNestedKey`, `MapClashExceptKey`, `MapExceptKey` both, `RuntimeTupleModelKey`, `SnapshotFold` both | `EXCEPT` on a variable of kind `BuiltNonInterval`: the key's kind depends on the function's form, or on the empty function's |
| `EmptyExcept` | `EXCEPT` on a `Listed` function with a key of another kind |
| `LazyApply`, `MapLazy` | an entry that fails (`\div` by 0), which TLC may never build |
| `LazyAlias` | the same, but it declines the whole check, so no trap is printed |
| `InternFunDomain`, `InternLazyDomain` | "a function set over a domain TLC keeps lazily" |
| `SubstScope`, `StandardReplace` | startup capture 0:0 of action `Next` is not canonical: a `FcnRcd` built in a form the canonical value does not keep |
| `SubsetFilterForms`, `member_java_set_nested` | startup definitions `F` (a `SetPred`) and `S` (`Nat`) are not canonical |
| `UnionGuardedBesideBitset` | traps of `\cup` on a value held whole (`on_arena_or_trap`, `SetCharge`) |
| `IntervalClash` | not looked at; stops on the base |

## What the code does not show
- HIR expressions have no source position, so a refusal's `ExprId` says nothing by itself. That is why the debug prints exist
- `Asked::Computed` and `Asked::EnumSets` (`analysis/forms.rs`) are deep questions: every set inside must be listed too. `held()` in `forms/kinds.rs` uses only these, so a listed set with lazy members counts as `Unknown`. There is no question about the outer set alone, as `Asked::Graph` is for functions
- `forms/variables.rs`, `visit`: a primed variable passed as an argument, such as `OrderSet(s')` in `RecAccumLoop`, marks the variable `escaped`, which drops every claim about it. Read from the code, not confirmed by a run
- TLC source read (`tlc2/value/impl`): `SetPredValue.member` goes to the listed set once the value is `converted`, and its `fingerPrint` calls `convertAndCache`. `SetCupValue`, `SetCapValue`, `SetDiffValue` and `UnionValue` test a member by their parts even after they were listed. So a filter stored in a state seems to be tested as a listed set, and the other lazy sets by their parts. This fits `LazyStoredFilt`: TLC ends with exit 11, not an error on `<<1, "a">>`. The body of `convertAndCache` was not read
- `UnionValue.union` is said, from memory, to combine at once only where every member is a `SetEnumValue`. Read it before using it

## Decisions
- The three rows that `cloud/jit-comparisons` answers are left to it, and the two that `cloud/union-lazy-operands` answers are left to it, as the brief asks. Neither branch had a finished report at that time
- Work stays on the brief's base and is not stacked on those branches, since everything is merged later. `union-lazy-operands` changes `sets.rs`, `members.rs`, `compare.rs`, `update.rs`, `entries.rs` and `forms/class.rs` heavily, so conflicts are likely
- No case was classed as an answer that a meaningless edit changes. No TLC run on edited specs was made

## Design idea, untested
1. Owner: `analysis/forms`. Make more forms known first, one commit each:
   - a question about the outer set alone, used with the member sort (members of a scalar sort hold no set)
   - a stored filter counts as listed after the state is fingerprinted
   - `UNION` of a non-empty set of lazy sets is lazy
   - selecting from a literal tuple or record follows to the part
   - a filter's name keeps the source of the value bound to it
   - an argument marks a variable `escaped` only where the callee assigns that parameter
2. Then delete `SetVal::Opaque` and give `SetVal::Doubtful` the case of a set of unknown class. Use its value only where the forms cannot differ:
   - listing it fails nowhere (a failure is a trap, as TLC may not list it) and has no effect
   - the tested member is of the same kind as its members (`settles` in `specialize/kinds.rs`)
   - it is not empty at run time, since an empty lazy set can hide parts of another kind: `{"a"} \X {}` fails on `<<1, 2>>` where the empty set answers FALSE
   - Open: a lazy base with members of two kinds, all of one kind removed by a filter. I believe only `ToString` or a Java method can do that without an error, but that is an argument, not a proof
3. The `EXCEPT`, function entry, lazy domain and startup rows have no design yet

## v0.4.0 tests from `origin/cloud/data:jit-set-forms.tsv`
None is dealt with yet:
- `a_listed_sequence_cut_past_its_end_exits_as_tlc_does`
- `a_sequence_from_a_listed_set_is_cut_and_grown`
- `conditional_members_too_varied_to_list_union_with_a_built_set`
- `listed_subseq_edge_cases_match_tlc`
- `a_wide_bitset_takes_a_sparse_sets_members_in_a_union`

`results/release-inventory.json` was not looked at, so what it needs is not known.

## Checks
Run: `cargo check --locked -p warpspec --tests` (passes on the base), debug builds, the comparisons above.

Not run, all still to do: `cargo fmt --all -- --check`, clippy for the workspace and `xtask`, every `--lib` and integration test, root suites, `soundness_audit` modules, `cargo xtask check-arch`, `cargo xtask check-internal-ids`, compile time and peak memory on the corpus, any neighbour of the rows.

## Remaining steps
1. Rebuild the tools and the harness, fetch the other branches and compare the rows again on their current heads
2. Write `DESIGN.md` on the report branch
3. Set rows (`Opaque`), then lazy function set domains, `EXCEPT`, unbuilt entries, startup values, the guarded union. One commit per rule, each with a test shown failing without the fix
4. Revert the debug prints
5. Put back v0.4.0's expectation where `tests/check.rs` or `crates/gen/tests` expects a stop, and cover the five tests above
6. All rows on `jit`, `interp`, `auto`, `--compact` and `--spill`, and the brief's neighbours: operands swapped, members reordered, one level deeper in a tuple, record, set and function, under `SYMMETRY` or `VIEW`
7. The checks listed above, documentation and changelog, then the final report

## Messages after the brief
Only one task came by message, the one that asked for this handover:

> This session has to continue in a new one that runs without approval prompts. Nothing is wrong with your work. Please do only this now:
> 1. Start nothing new. Let a check that is already running finish only if it needs less than 5 more minutes, otherwise stop it.
> 2. Commit work in progress and push it to your cloud/ branch, even if it does not build (say so in the commit subject).
> 3. Rewrite REPORT.md on your report branch for a reader who has none of this session's memory: what is done with commits, what is in progress and its exact state, every decision with its reason, what you learned that the code does not show, every check with its result and which are still to run, each remaining step in order, and the full text of every task or answer you were given by message after the brief. If all your work is really finished and checked, its first line is the usual DONE line. Otherwise its first line is: HANDOVER: full commit SHA of your cloud/ branch.
> 4. Push the report last. After that push nothing more and do nothing more, whatever message arrives: another session then writes to this branch.

The environment also sent this notice several times:

> One of your commands was slow. From now on, make slow commands finish sooner. Still run every test and check you normally would, just as often, including the slow ones. Split slow commands, such as test suites, into parts that don't depend on each other and run them at the same time in one tool call. When you write a script to check or measure something, make it finish in about a minute, unless you need a longer run to get a reliable answer. Don't save time in a way that could overload the computer, damage the user's project, or make the results less reliable. Before deleting something you didn't create, look at what it contains, and ask first if it holds anything the user didn't mention. Still ask for authorization when you normally would, and keep working if the user asked you to.

I kept to one cargo command at a time in a checkout, as the brief says, and ran model checks side by side.

## Harness
`S=<scratch directory> python3 cmp.py BINARY rows.txt jit,interp,auto,compact,spill -v`. It caches TLC's answers in `$S/tlc-cache`. The 33 rows take about 30 s for one mode with a debug build. It compares traces and states as sorted characters, so a different order inside a state does not show.

### rows.txt
```
specs/regress/GuardedCase.tla
specs/regress/InternSym.tla
specs/regress/InternSym.tla specs/regress/InternSymTrace.cfg
specs/regress/MemFilter.tla
specs/regress/RecAccumLoop.tla
tests/specs/ListedSeqOps.tla
tests/specs/ListedSubSeqAlwaysError.tla
tests/specs/ListedSubSeqEdgeCases.tla
tests/specs/ListedSubSeqError.tla
tests/specs/tlc/LazyStoredFilt.tla
tests/specs/tlc/LazyTupCupFiltMem.tla
specs/regress/EnumExceptKinds.tla
specs/regress/ExceptNullableNestedKey.tla
specs/regress/MapClash.tla specs/regress/MapClashExceptKey.cfg
specs/regress/MapExceptKey.tla specs/regress/MapExceptKeyHolds.cfg
specs/regress/MapExceptKey.tla specs/regress/MapExceptKeyInner.cfg
specs/regress/RuntimeTupleModelKey.tla
specs/regress/SnapshotFold.tla
specs/regress/SnapshotFold.tla specs/regress/SnapshotFoldUnfair.cfg
specs/regress/VariantMsgs.tla
specs/regress/VariantMsgs.tla specs/regress/VariantMsgsTrace.cfg
specs/regress/EmptyExcept.tla
specs/regress/LazyAlias.tla
specs/regress/LazyApply.tla
specs/regress/MapLazy.tla specs/regress/MapLazyHolds.cfg
specs/regress/InternFunDomain.tla
specs/regress/InternLazyDomain.tla
specs/regress/SubstScope.tla
tests/specs/tier0/StandardReplace.tla
specs/regress/SubsetFilterForms.tla
tests/specs/tlc/cases/member_java_set_nested/M.tla
tests/specs/UnionGuardedBesideBitset.tla
tests/specs/tlc/IntervalClash.tla
```

### cmp.py
```python
#!/usr/bin/env python3
"""cmp.py BIN ROWS [modes] : compare runs with TLC (cached) and print one line per row"""
import sys,os,subprocess,json,re,hashlib,tempfile,shutil
from concurrent.futures import ThreadPoolExecutor
S=os.environ['S']; R='/home/user/warpspec'
MODES={'jit':['--cpu-backend','jit','--no-cache'],'interp':['--cpu-backend','interp'],
 'auto':['--no-cache'],'compact':['--compact','4096','--no-cache'],'spill':['--spill','@','--no-cache']}
JAR=f'{R}/tools/tla2tools.jar:{R}/tools/CommunityModules-deps.jar'
CACHE=S+'/tlc-cache'; os.makedirs(CACHE,exist_ok=True)
def norm(s): return re.sub(r'\s+','',s)
def tlc(spec,cfg):
    h=hashlib.sha256((open(spec).read()+'\0'+open(cfg).read()+spec).encode()).hexdigest()[:20]
    f=f'{CACHE}/{h}'
    if os.path.exists(f): return json.load(open(f))
    d=tempfile.mkdtemp(dir=S)
    env={k:v for k,v in os.environ.items() if k not in('JAVA_TOOL_OPTIONS','_JAVA_OPTIONS')}
    p=subprocess.run(['java','-XX:+UseSerialGC','-Xmx1500m','-cp',JAR,'tlc2.TLC','-tool','-workers','1','-noGenerateSpecTE','-metadir',d,'-config',cfg,spec],capture_output=True,text=True,env=env,cwd=d,timeout=300)
    shutil.rmtree(d,ignore_errors=True)
    o=p.stdout
    msgs=re.findall(r'@!@!@STARTMSG (\d+):\d+ @!@!@\n(.*?)@!@!@ENDMSG',o,re.S)
    outside=re.sub(r'@!@!@STARTMSG.*?@!@!@ENDMSG \d+ @!@!@\n','',o,flags=re.S)
    outside='\n'.join(l for l in outside.split('\n') if not re.match(r'(Parsing file|Semantic processing|Linting of|Picked up|Starting\.\.\.)',l)).strip()
    gen=dis=dep=None; trace=[]; errs=[]; back=None
    for c,m in msgs:
        if c=='2199':
            a=re.search(r'([\d,]+) states generated.*?([\d,]+) distinct',m); gen,dis=[int(x.replace(',','')) for x in a.groups()]
        if c=='2194': dep=int(re.search(r'is (\d+)',m)[1])
        if c=='2217': 
            b=m.split('\n',1)[1]; trace.append(norm(re.sub(r'^/\\ ','',b,flags=re.M)))
        k=re.search(r'(?:While working on the initial state:|violated by the initial state:)\n(.*)',m,re.S)
        if k: trace.append(norm(re.sub(r'^/\\ ','',k[1],flags=re.M)))
        if c in('1000','2110','2107','2114','2111','2112','2113','2116','2103','2132'): errs.append(m.strip()[:300])
    r=dict(exit=p.returncode,gen=gen,dis=dis,dep=dep,trace=trace,prints=outside,errs=errs,raw=o[-3000:] if gen is None else '')
    json.dump(r,open(f,'w')); return r
def ws(b,spec,cfg,mode):
    a=list(MODES[mode]); d=None
    if '@' in a: d=tempfile.mkdtemp(dir=S); a[a.index('@')]=d
    c=[b,'check',spec,cfg,'--json','--threads','1']+a
    try: p=subprocess.run(c,capture_output=True,text=True,timeout=300)
    except subprocess.TimeoutExpired: return dict(exit='timeout',gen=None,dis=None,dep=None,trace=[],prints=[],why='timeout')
    finally:
        if d: shutil.rmtree(d,ignore_errors=True)
    try: j=json.loads(p.stdout)
    except Exception: return dict(exit=p.returncode,gen=None,dis=None,dep=None,trace=[],prints=[],why=(p.stderr+p.stdout)[-300:])
    st=j.get('stats') or j.get('stopped_bfs') or j.get('compiled_bfs') or {}
    e=j.get('error') or {}
    def t(s):
        m=s.get('tla') or {}
        return norm(''.join(f'{k}={v}' for k,v in m.items()))
    tr=j.get('trace') or []
    return dict(exit=j['exit_code'],res=j['result'],gen=st.get('generated'),dis=st.get('distinct'),dep=st.get('depth'),trace=[t(x) for x in tr],prints=j.get('prints') or [],why=((j.get('compile') or {}).get('reason') or '')+': '+(e.get('message') or '')[:230] if j['result']=='stopped' else '',err=e.get('message'),be=j.get('cpu_backend'),viol=j.get('violation'),t=j['timings']['total_s'],notes=j.get('notes'))
def judge(t,w):
    if w.get('res')=='stopped' or w['exit']=='timeout' or w['gen'] is None and w['exit'] not in (0,): 
        if w.get('res')!='ok' and w['exit']==1 or w['exit']=='timeout': return 'STOP'
    bad=[k for k in('exit','gen','dis','dep') if t[k]!=w[k]]
    srt=lambda l:[''.join(sorted(x)) for x in l]
    if srt(t['trace'])!=srt(w['trace']): bad.append('trace')
    pr=norm(t['prints']); wr=norm(''.join(str(x) for x in w['prints']))
    if pr!=wr: bad.append('prints')
    return 'ok' if not bad else 'DIFF('+','.join(f"{k}:{w.get(k)}" if k in('exit','gen','dis','dep') else k for k in bad)+')'
def main():
    b=sys.argv[1]; rows=[l.split() for l in open(sys.argv[2]) if l.strip() and l[0]!='#']
    modes=sys.argv[3].split(',') if len(sys.argv)>3 else ['jit']
    os.chdir(R)
    def one(r):
        spec=r[0]; cfg=r[1] if len(r)>1 else spec[:-4]+'.cfg'
        spec=os.path.abspath(spec); cfg=os.path.abspath(cfg)
        t=tlc(spec,cfg); return r,t,{m:ws(b,spec,cfg,m) for m in modes}
    with ThreadPoolExecutor(4) as ex: res=list(ex.map(one,rows))
    tot={m:0 for m in modes}
    for r,t,w in res:
        js={m:judge(t,w[m]) for m in modes}
        for m in modes: tot[m]+=js[m]=='ok'
        n=' '.join(os.path.basename(x) for x in r)
        if n.startswith('M.'): n=r[0].split('/')[-2]
        print(f"{n:52} TLC {t['exit']} {t['gen']}/{t['dis']} d{t['dep']}  "+'  '.join(f'{m}={v}' for m,v in js.items()))
        if '-v' in sys.argv:
            for m in modes:
                if js[m]!='ok': print('      ',m,w[m].get('why') or w[m].get('err'), w[m]['exit'])
    print('ok of',len(rows),tot)
main()
```

### dbg.sh
```bash
#!/bin/bash
# dbg.sh spec [cfg]: what the compiler refused
cd /home/user/warpspec
WSDBG=1 timeout 60 ./target/debug/warpspec check "$@" --cpu-backend jit --no-cache --json 2>&1 | grep -v '^{' | sort | uniq -c | sed -E 's/reference: Some\([^)]*\), named_as_variable: false, let_private: false, level_body: None/_/g; s/reference: None, named_as_variable: false, let_private: false, level_body: None/_/g' | cut -c1-700 | head -${N:-12}
```
