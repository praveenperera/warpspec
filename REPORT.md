WORKING
Mode: 1 auto

A second session continues this work since 2027-01-02 14:00 UTC. Its setup works: clone, push, stable Rust 1.100.1, TLC built from `faafd1753`, v0.4.0 binary, 60 GB free.
The table below was measured again by it and holds.

# Operators on values whose kind is known only while the check runs

Written for a reader who knows only the brief. The brief is the task text given at the start of the session ("Operators on
values whose kind is known only while the check runs"). Base of the branch: `7e32ce302`.

**State: 6 of the 19 table lines are done. 13 are open. The code builds. The full suites have not been run.**

## Setup
| Item | State |
| --- | --- |
| Clone, fetch, push | work |
| Rust | 1.100.1 stable |
| TLC | built from tlaplus `faafd1753` with Ant 1.10.15 and Java 21; the CommunityModules checksum matches the workflow |
| WarpSpec v0.4.0 | the release binary runs and prints `warpspec 0.4.0` |
| Free disk | 59 GB at the start |
| `cargo check --locked -p warpspec --tests` | 53.3 s. Debug build 62 s, a rebuild after a `gen` change 16 to 20 s |

`tools/` is ignored by Git, and the scratch files were outside the checkout, so a new machine has to build TLC and download both again.

## Done, pushed on `cloud/jit-runtime-kinds`
| Commit | Rule |
| --- | --- |
| `77a92000c` Fail where an invariant is no Boolean | An invariant is read with `Demand::Truth("an invariant")` like every other Boolean. `Demand::Invariant`, `invariant_truth` and `invariant_boolean` are deleted. `crates/gen/tests/pipeline_parity.rs`: `NonBooleanInvStatic` and `NonBooleanInvConditional` now expect `.compiles(...)` |
| `6bc16ac2e` Ask that a bound is a set before the next one | `Spec::enumerable` (`specialize/sets.rs`) is the one owner. For a value held whole it emits `ArenaOp::SetSize`, which raises TLC's `EvalError` with a position. `func_set` (`value/build.rs`) leaves values that are no set out of its case split. `tests/check.rs`: the expected stop of `InternActionBadDom` on `jit` and `rustc` is removed, so 75 is required again |
| `68f934284` Test values whose kind a run decides | `tests/soundness_audit/runtime_kinds.rs`, and its entry in `xtask/src/audit.rs` |

## Comparison with TLC and v0.4.0
Exit, generated, distinct, depth and every state of the trace were compared. Printed lines were not compared by the script; the
audit cases do assert that nothing is printed. "All" is `jit`, `interp`, default, `--compact 2^16` and `--spill`, in a debug build.

| Row | TLC | v0.4.0 `jit` | Base `jit` | Now |
| --- | --- | --- | --- | --- |
| InvNotBoolean | 75, 1/1 | same | refused | all agree |
| InvRuntimeNotBoolean | 75, 1/1 | same | refused | all agree |
| cfg_name_scoped_level/M | 75, 1/1 | same | refused | all agree |
| NonSetDomain, NonSetDomainExists.cfg | 75, 1/1 | same | `encoding_overflow` | all agree |
| NonSetDomain, NonSetDomainIn.cfg | 75, 1/1 | same | stopped | all agree |
| InternActionBadDom | 75, 5/5 | same | stopped | all agree |
| the other 12 `specs/regress` lines | TLC gives the brief's numbers | only some were seen: MapToSeq, VarExceptDynamicKey, VarRecordDomain, InternNewNames, InternSkippedNames, MapSeqConstraint, MapTupleKey, SetMapCard and EmptySelect agree with the brief | stopped where seen | **open** |
| MCNano | not run | not run | not run | **open** |

Neighbours: 15 for the invariant rule and 19 for the bound rule. Every one agrees with TLC on all engines, with one exception:
`--compact` under a cfg VIEW stops ("--compact under the cfg's VIEW is not supported"). That refusal is older than this work and I left it.

Two neighbours, `[(IF x = 1 THEN 1 ELSE {1}) -> {1}]` and `[1..1 -> (IF x = 1 THEN 1 ELSE {1})]`, stopped the **default** check too, with
"compiled evidence differs from the started interpreter: claimed initial failure did not repeat". The case split compared a set with
an integer by TLC's `=`, which fails. I saw this after the first half of the bound rule was in and did not run it on the base commit,
so I do not know whether the base has it. v0.4.0 answered the second one.

## Decisions
| Decision | Reason |
| --- | --- |
| An invariant needs no demand of its own | The old reason, that replay cannot claim `NotBoolean`, no longer holds: `CheckRaised::claimed` (`crates/interp/src/check/verdict.rs`) maps it to the core error class |
| Check a bound in `enumerable`, not where the loop lists members | TLC asks that each bound is a set before it evaluates the next. The neighbours with two bad bounds, in both orders, confirm it. The cost is one more arena call per bound held whole; **its time was not measured** |
| Audit cases run on `interp`, cold default, and `jit` exact, compact and spill. `rustc` runs one case, in the group `both_compiled_backends` | Three `rustc` compiles per case took the run past 110 s. `cloud/cranelift-only` removes that backend from the product. `AGENTS.md` still asks for both CPU backends, so that group is there |
| No `DESIGN.md` yet | The two rules done were plain from the code. Sequences, functions and products (below) probably need one |
| No case reported as a possible expected stop | None was found so far |

## What the code does not show
- A value with no register form has `Sort::Dynamic` and is held whole. `ArenaOp` (`core_ir/term.rs`) has TLC's operations on it, each with
  its own fault cause, and `on_arena` gives the fault a position. `of_kind` converts with TLC's error, `convert` with an encoding stop.
  These look like the base for the one way to read an operand.
- Most open refusals are for a static sort that is neither the expected one nor `Dynamic`, usually `Sort::Function` or
  `Sort::Variants`. Changing such a value to its whole form with `whole` and then using the arena operation is an idea I have not tried.
- The arena exists only for CPU targets and not while a VIEW key is computed (`has_arena`), so a GPU target needs the old path or a refusal.
- `func_set_cases` splits over at most 32 listed pairs. It is the limit `SetMapCard` meets.
- `sequence_prefix` (`builtin/sequence.rs`) already tests at run time that a function's domain is `1..n`. The rule for sequences could take that over.
- Other branches change the same files: `jit-comparisons` (`compare.rs`, `update.rs`, `access.rs`, `varying.rs`, `sets/members.rs`),
  `union-lazy-operands` (`enumerable`'s callers through a new `domain_set`, `value/build.rs`, `sets/members.rs`, `value.rs`),
  `jit-representation` (`binds.rs`, `build.rs`, `lower/**`). I read their diffs for `binds.rs` only, and compared no row with their reports.

## Checks
| Check | Result |
| --- | --- |
| `cargo build --locked -p warpspec` | passes |
| `cargo fmt --all -- --check` | clean |
| `soundness_audit runtime_kinds`, without `both_compiled_backends` | 18 passed |
| `soundness_audit runtime_kinds::both_compiled_backends` | **not run** |
| `warpspec-gen --lib` | 85 passed |
| `warpspec-gen` tests `checkpoint_coordination`, `corpus_coverage`, `hostile_text`, `analysis_models` (3 ignored), `jit_perf_parity`, `layout_register_forms`, `let_provenance`, `io_replay`, `maps` | pass |
| `warpspec-gen` tests `context_matrix`, `finite_domains` | cut off by my limit of 100 s, no failure up to there. No verdict |
| The other `warpspec-gen` tests, `pipeline_parity` with its two changed expectations among them | **not run**: I stopped the suite for this handover |
| `tests/check.rs` after the edit | **not run** |
| New tests shown failing without the fix | the six rows failed on the base binary; the audit cases themselves were **not** run without the fix |
| clippy for the workspace and `xtask`, `check-arch`, `check-internal-ids`, root suites, other audit modules, `xtask` tests | **not run** |
| Compile time and peak memory on corpus models | **not measured** |

Known: the variant `Want::Passes` in `runtime_kinds.rs` is unused and gives a `dead_code` warning, which clippy with `-D warnings` will
reject until a passing case is added. `results/release-inventory.json` was not touched; a new audit module probably needs an entry there
and timings in `scripts/ci_test_timings.json`, which I did not check.

## Remaining steps, in order
1. Run `pipeline_parity`, then `interned_action_exists_and_sparse_union_edge_cases_match_tlc` in `tests/check.rs`, then `both_compiled_backends`.
2. The two tests of `origin/cloud/data:jit-runtime-kinds.tsv`, both in `tests/soundness_audit/interval_set_rep.rs`:
   `mixed_boolean_condition_is_checked_where_tlc_evaluates_it` and `mixed_boolean_value_is_tlc_error_only_where_reached`. They accept a stop on `jit`
   through `compiled_stop` unless the case is in `COMPILED`. The invariant rule may already answer more of them. Not run or changed so far.
3. The open rows, one rule per commit. The places are the brief's; only the lines marked "read" did I look at.
   - Sequences: `MapCmpErr` with `MapCmpErrInSeq.cfg` and `MapToSeq` (`sets/members.rs`, `SetVal::Sequences`, read: refuses every function sort);
     `MapSeqConstraint` (`builtin.rs`, `B::Len`, read: refuses every sort that is no sequence); then `Head`, `Tail`, `SubSeq`, `Append`, `\o`, which refuse alike.
   - Strings as sequences: `InternNewNames`, `InternSkippedNames` (`head_tail`, read: `Tail` of a string). The specs say the order of such strings is that of their first use.
   - Products: `MapProductKey` with both configs (`sets/members.rs`, `SetVal::Product`, read: refuses `Sort::Function`). For `Str` TLC's 75 4/1 is right, not v0.4.0's 1/1.
   - A record field chosen at run time: `VarExceptDynamicKey`, `VarRecordDomain` (`lower/walk/access.rs`, read: "a variant field chosen at run time").
   - `MapTupleKey` (`func_cons`, read: "a function constructor mixing a tuple bound with others").
   - `SetMapCard` (`func_set`, read: "a set of functions over a set known only at run time").
   - `EmptySelect` (`value/compare.rs:591`), not looked into.
   - `MCNano` ("EXCEPT on a possibly unconverted lazy function", `value/update.rs`, read only). Needs the Examples corpus, which was not fetched.
4. `tests/check.rs`, `interned_specs_check_on_cranelift_without_a_rust_toolchain`: its list `left_to_the_interpreter` holds `InternFunDomain`, `InternLazyDomain`,
   `InternNewNames`, `InternSkippedNames`, `InternLoopEffects`, `SetMapCard`. Take out each that answers. `InternLoopEffects` is refused for an effect, which another branch owns.
5. Neighbours for each rule as the brief asks: operands swapped, members reordered, one level deeper in a tuple, record, set and function, under `SYMMETRY` and `VIEW`. Compare printed lines too.
6. Changelog and documentation lines (none written yet), then every check marked not run, and the compile time and memory comparison.

## Messages after the brief
One, from a script or another session on the owner's account. In full:

> [SCHEDULED TASK - AUTOMATED FIRING OF A CONFIGURED PROMPT]
> This session has to continue in a new one that runs without approval prompts. Nothing is wrong with your work. Please do only this now:
> 1. Start nothing new. Let a check that is already running finish only if it needs less than 5 more minutes, otherwise stop it.
> 2. Commit work in progress and push it to your cloud/ branch, even if it does not build (say so in the commit subject).
> 3. Rewrite REPORT.md on your report branch for a reader who has none of this session's memory: what is done with commits, what is in progress and its exact state, every decision with its reason, what you learned that the code does not show, every check with its result and which are still to run, each remaining step in order, and the full text of every task or answer you were given by message after the brief. If all your work is really finished and checked, its first line is the usual DONE line. Otherwise its first line is: HANDOVER: full commit SHA of your cloud/ branch.
> 4. Push the report last. After that push nothing more and do nothing more, whatever message arrives: another session then writes to this branch.

The session's system prompt also asked me to keep commands short by running independent parts side by side, without skipping checks.
Cargo itself ran one command at a time, as the brief requires; built test binaries ran four at a time.

## Scripts
They expect `S` (a scratch directory), `$S/w4` (the v0.4.0 binary) and the jars in `tools/`.

`python3 cmp.py FILE ENGINES` compares each spec with the first engine. `FILE` lists `spec.tla [config.cfg]` per line, or is a `.b` bundle of small specs.
`cmp.py`:
```python
#!/usr/bin/env python3
"""cmp.py LIST OUT [-e engine,...] : run rows side by side, 4 at once; print exit gen/distinct/depth + trace/print digest"""
import sys,subprocess,re,os,concurrent.futures as cf,hashlib,tempfile,json,time
S=os.environ['S']; R='/home/user/warpspec'
W=os.environ.get('W',R+'/target/debug/warpspec')
ENG={'tlc':None,'w4':[S+'/w4','--cpu-backend','jit'],'w4i':[S+'/w4','--cpu-backend','interp'],
 'jit':[W,'--cpu-backend','jit'],'interp':[W,'--cpu-backend','interp'],'auto':[W],
 'compact':[W,'--compact','2^16'],'spill':[W,'--spill']}
T=int(os.environ.get('T','50'))
def run(job):
    spec,cfg,flags,eng=job
    spec=os.path.abspath(spec); d=os.path.dirname(spec); cfg=cfg and (cfg if os.path.isabs(cfg) else os.path.join(d,cfg))
    tmp=tempfile.mkdtemp(dir=S+'/runs')
    if eng=='tlc':
        c=['java','-Xmx1500m','-XX:+UseParallelGC','-Dtlc2.tool.fp.FPSet.impl=tlc2.tool.fp.OffHeapDiskFPSet','-cp',R+'/tools/tla2tools.jar:'+R+'/tools/CommunityModules-deps.jar:'+d,'tlc2.TLC','-workers','1','-metadir',tmp,'-noGenerateSpecTE']
        c+= [f for f in flags if f=='-deadlock']
        if cfg: c+=['-config',cfg]
        c+=[spec]
    else:
        c=ENG[eng][:1]+['check']+ENG[eng][1:]
        if eng=='spill': c+=[tmp+'/sp']
        c+=[f for f in flags]
        c+=['--json']
        c+=[spec]+([cfg] if cfg else [])
    t=time.time()
    try: p=subprocess.run(c,capture_output=True,text=True,timeout=T,cwd=tmp); ex=p.returncode; o=p.stdout+p.stderr
    except subprocess.TimeoutExpired as x: ex='T/O'; o=(x.stdout or b'').decode()
    open(f"{tmp}/out","w").write(' '.join(c)+'\n'+o)
    g=re.findall(r'([\d,]+) states generated, ([\d,]+) distinct',o); dp=re.findall(r'depth of the complete state graph search is (\d+)|depth (\d+)',o)
    cnt='/'.join(x.replace(',','') for x in g[-1]) if g else '-'
    st=re.findall(r'(?m)^(?:State )(\d+):.*\n((?:(?!State |\d+ states|Error|The |Finished).*\n)*)',o)
    tr=hashlib.md5(re.sub(r'\s+','',''.join(a+b for a,b in st)).encode()).hexdigest()[:4] if st else '-'
    blocks=re.findall(r'(?m)^State (\d+):[^\n]*\n((?:.+\n)*)',o)
    if not blocks and 'While working on the initial state' in o: blocks=re.findall(r'(While working) on the initial state:\n((?:.+\n)*)',o)
    txt=[]
    for _,b in blocks:
        b=b if b.startswith('/\\') else '/\\ '+b
        txt.append(sorted(re.sub(r'\s+','',x) for x in re.split(r'(?m)^/\\ ',b) if x.strip()))
    st=blocks; tr=hashlib.md5(json.dumps(txt).encode()).hexdigest()[:4]
    err=[l for l in o.splitlines() if re.match(r'(?i)(error|warpspec: |\s*= )',l)][:3]
    if eng!='tlc':
        try:
            j=json.loads(o[o.index('{'):o.rindex('}')+1]); open(f"{tmp}/json","w").write(json.dumps(j,indent=1))
            s=j.get('stats') or j.get('compiled_bfs') or j.get('stopped_bfs') or {}
            cnt='/'.join(str(s.get(k,'-')) for k in ('generated','distinct'))
            states=j.get('trace') or []
            txt=[sorted(re.sub(r'\s+','',k+'='+v) for k,v in x['tla'].items()) for x in states]
            pr=[re.sub(r'\s+',' ',str(x)) for x in j.get('prints') or []]
            e=j.get('error') or {}
            return job,ex,cnt,str(s.get('depth','-')),len(states),hashlib.md5(json.dumps(txt).encode()).hexdigest()[:4],tmp,([e.get('kind') or '',str(e.get('message'))[:200]] if e else [])+(['prints:%d'%len(pr)] if pr else []),time.time()-t
        except Exception as x: err=[repr(x)]+o.splitlines()[:2]
    return job,ex,cnt,(''.join(dp[-1]) if dp else '-'),len(st),tr,tmp,err,time.time()-t
def bundle(path):
    """=== Name / module body / --- cfg lines ; returns jobs"""
    out=[];d=S+'/n/'+os.path.basename(path).split('.')[0]; os.makedirs(d,exist_ok=True)
    for part in re.split(r'(?m)^=== ',open(path).read())[1:]:
        name,rest=part.split('\n',1); body,cfg=rest.split('\n---\n') if '\n---\n' in rest else (rest,'')
        cfg=cfg.strip()
        if 'INIT' not in cfg and 'SPECIFICATION' not in cfg: cfg='INIT Init\nNEXT Next\n'+cfg
        if re.search(r'(?m)^Inv\b',body) and 'INVARIANT' not in cfg: cfg+='\nINVARIANT Inv'
        if 'CHECK_DEADLOCK' not in cfg: cfg+='\nCHECK_DEADLOCK FALSE'
        if 'EXTENDS' not in body: body='EXTENDS Integers, Sequences, FiniteSets, TLC\n'+body
        open(f'{d}/{name}.tla','w').write(f'---- MODULE {name} ----\n{body.rstrip()}\n====\n'); open(f'{d}/{name}.cfg','w').write(cfg+'\n')
        out.append((f'{d}/{name}.tla',None,[]))
    return out
if __name__=='__main__':
    os.makedirs(S+'/runs',exist_ok=True)
    engs=sys.argv[2].split(','); specs=[]
    if sys.argv[1].endswith('.b'): specs=bundle(sys.argv[1])
    else:
        for l in open(sys.argv[1]):
            l=l.strip()
            if not l or l[0]=='#': continue
            f=l.split(); specs.append((f[0],next((x for x in f[1:] if x.endswith('.cfg')),None),[x for x in f[1:] if x.startswith('-')]))
    only=os.environ.get('ONLY')
    if only: specs=[x for x in specs if re.search(only,x[0])]
    jobs=[(a,b,c,e) for a,b,c in specs for e in engs]
    with cf.ThreadPoolExecutor(4) as ex: rs=list(ex.map(run,jobs))
    by={}
    for r in rs: by.setdefault(r[0][:2],[]).append(r)
    bad=0
    for (spec,cfg),xs in by.items():
        key=lambda r:(r[1],r[2],r[3],r[4],r[5])
        ref=key(xs[0]); diff=[r for r in xs[1:] if key(r)!=ref]
        name=os.path.basename(spec)[:-4]+('/'+cfg[:-4] if cfg else '')
        print(f"{name:34} {xs[0][0][3]} {ref[0]} {ref[1]} d{ref[2]} tr{ref[3]}:{ref[4]}  same: {','.join(r[0][3] for r in xs[1:] if key(r)==ref)}")
        for r in diff:
            bad+=r[0][3] not in ('w4','w4i'); print(f"      {r[0][3]:7} {r[1]} {r[2]} d{r[3]} tr{r[4]}:{r[5]} {r[8]:.1f}s {os.path.basename(r[6])} "+' | '.join(r[7]).replace(chr(10),' ')[:170])
    print('differ:',bad)
```

`mkcase.py` writes cases for `runtime_kinds.rs` from a bundle, after checking that `jit` equals TLC:
```python
"""mkcase.py bundle group 'doc' name=SPEC ... : append a case group, after checking jit == TLC"""
import sys,os,json,re
sys.argv_=sys.argv; S=os.environ['S']; sys.path.insert(0,S)
import cmp
b,group,doc=sys.argv[1:4]; picks=[x.split('=') for x in sys.argv[4:]]
jobs={os.path.basename(j[0])[:-4]:j for j in cmp.bundle(b)}
def rs(s):
    return 'r#"'+s+'"#' if '"' in s or '\\' in s else '"'+s+'"'
out=[f"\ncrate::support::case_tests! {{"]
for l in doc.split('\n'): out.append('    /// '+l)
out.append(f"    {group}, {os.environ.get('FN','agrees')};")
for name,spec in picks:
    sp,cfg,fl=jobs[spec]; t=cmp.run((sp,cfg,fl,'tlc')); j=cmp.run((sp,cfg,fl,'jit'))
    assert t[1:6]==j[1:6],(name,t,j)
    v=json.load(open(j[6]+'/json')); s=v.get('stats') or v.get('compiled_bfs') or v['stopped_bfs']
    tot='(%d, %d, %d)'%(s['distinct'],s['generated'],s['depth'])
    tr='&['+', '.join(rs(json.dumps(x['tla'],separators=(',',':'),ensure_ascii=False)) for x in v.get('trace') or [])+']'
    if v['exit_code']==0: w=f'Want::Passes({tot})'
    elif v['exit_code']==12: w=f'Want::Violates("{v["violation"]["property"]}", {tot}, {tr})'
    elif v['error'].get('invariant'): w=f'Want::Fails({v["exit_code"]}, "{v["error"]["invariant"]}", {tot}, {tr})'
    else: w=f'Want::Stops({v["exit_code"]}, "{v["error"]["kind"]}", {tot}, {tr})'
    txt=open(sp).read().split('\n'); ext=1 if txt[1].startswith('EXTENDS') else 0
    body='\n'.join(txt[2:]).replace('\n====\n','').rstrip('\n')
    c=[l for l in open(sp[:-4]+'.cfg').read().split('\n') if l and not re.match('INIT Init|NEXT Next|CHECK_DEADLOCK',l)]
    out.append(f"    {name} => Case {{\n        body: {rs(body)},\n        cfg: {json.dumps(chr(10).join(c))},\n        want: {w},\n    }},")
out.append("}\n")
open('/home/user/warpspec/tests/soundness_audit/runtime_kinds.rs','a').write('\n'.join(out))
```

Neighbours of the invariant rule, `inv.b`:
```
=== I1
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == IF x = 2 THEN 5 ELSE TRUE
=== I2
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == IF x = 2 THEN <<1>> ELSE TRUE
=== I3
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == x + 1
=== I4
VARIABLE x
Init == x \in 0..1
Next == x < 3 /\ x' = x + 1
Inv == {x}
=== I5
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == IF x = 1 THEN {} ELSE x < 9
=== I6
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == [a |-> x]
=== I8
VARIABLE x
Init == x = TRUE
Next == x' = 3
Inv == x
=== I9
VARIABLE x
Init == x = TRUE
Next == x' = FALSE \/ x' = 3
A == TRUE
Inv == x = x /\ A
B == x
---
INVARIANTS A Inv B
=== I10
VARIABLE x
Init == x = <<TRUE>>
Next == x' \in {<<3>>, <<TRUE, 1>>}
Inv == x[1]
=== I11
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == IF x = 1 THEN "a" ELSE TRUE
=== I12
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
V == x
Inv == LET f == [i \in 0..3 |-> IF i = 2 THEN i ELSE TRUE] IN f[x]
---
VIEW V
=== I13
CONSTANT P
VARIABLE x
Init == x \in [P -> {0}]
Next == \E p \in P: x' = [x EXCEPT ![p] = 1]
S == Permutations(P)
Inv == IF \A p \in P : x[p] = 1 THEN x ELSE TRUE
---
CONSTANT P = {a, b}
SYMMETRY S
=== I14
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == CASE x = 2 -> x [] OTHER -> TRUE
=== I15
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == (x < 2) /\ (IF x = 1 THEN 7 ELSE TRUE)
=== I16
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == (IF x = 1 THEN 7 ELSE TRUE) /\ (x < 2)
```

Neighbours of the bound rule, `dom.b`:
```
=== D1
VARIABLE x
Init == x = 0
Next == \E i \in (IF x = 1 THEN x ELSE {1}) : x' = i
=== D2
VARIABLE x
Init == x = 0
Next == \E i \in (IF x = 1 THEN x ELSE {1}), j \in (IF x = 1 THEN <<1>>[2] ELSE {1}) : x' = i
=== D3
VARIABLE x
Init == x = 0
Next == \E j \in (IF x = 1 THEN <<1>>[2] ELSE {1}), i \in (IF x = 1 THEN x ELSE {1}) : x' = i
=== D4
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == \A i \in (IF x = 1 THEN <<1, 2>> ELSE {1}) : i = 1
=== D5
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == {i \in (IF x = 2 THEN "a" ELSE {1}) : i = 1} = {1}
=== D6
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == {i + 1 : i \in (IF x = 2 THEN [a |-> 1] ELSE {1})} = {2}
=== D7
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == (CHOOSE i \in (IF x = 2 THEN x ELSE {1}) : TRUE) = 1
=== D8
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == [i \in (IF x = 2 THEN x ELSE {1}) |-> 0] = <<0>>
=== D9
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == [a \in (IF x = 2 THEN x ELSE {1}) |-> 0][1] = 0
=== D10
VARIABLE x
Init == x = 0
Next == x' \in {} \/ x' \in (IF x = 1 THEN <<1>> ELSE {1})
=== D11
VARIABLE x
Init == x = 0
Next == x' \in (IF x = 1 THEN <<1>> ELSE {1}) \/ x' = 7
=== D12
VARIABLE x
Init == x = <<0, {1}>>
Next == \E i \in x[2] : x' = IF i = 2 THEN <<1, 1>> ELSE <<1, {2}>>
=== D13
VARIABLE x
Init == x = [a |-> {1}]
Next == \E i \in x.a : x' = [a |-> IF i = 2 THEN 5 ELSE {2}]
=== D14
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == \A i \in {}, j \in (IF x = 1 THEN 1 ELSE {1}) : i = 1
=== D15
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == Cardinality([(IF x = 1 THEN 1 ELSE {1}) -> {1}]) = 1
=== D16
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == Cardinality([a : (IF x = 1 THEN 1 ELSE {1}), b : {}]) < 1
=== D17
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == Cardinality({} \X (IF x = 1 THEN 1 ELSE {1})) < 1
=== D18
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == [1..1 -> (IF x = 1 THEN 1 ELSE {1})] = {<<1>>}
=== D19
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == [(IF x = 1 THEN {} ELSE {1}) -> (IF x = 2 THEN <<1>> ELSE {1})] # {}
```
