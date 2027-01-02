# random uses of whole IOUtils result records: cases v0.4.0 answers as TLC does and this commit stops on
if [ -z "${BIN:-}" ]; then
  cargo build --locked --bin warpspec; BIN=$PWD/target/debug/warpspec; CM=/tmp/cm.jar
  curl -fsSL --retry 3 -o $CM https://github.com/tlaplus/CommunityModules/releases/download/202612012002/CommunityModules-deps.jar
fi
export BIN CM
cat > /tmp/records.py <<'P'
import concurrent.futures as cf, json, os, random, re, subprocess, sys, tempfile, pathlib, collections
V = os.environ['V040']; BIN, JAR, CM, N = os.environ['BIN'], os.environ['TLA2TOOLS_JAR'], os.environ['CM'], int(sys.argv[1])
CALLS = ['IOExec(<<"echo", "a">>)', 'IOExec(<<"echo", "b">>)', 'IOExec(<<"echo", "a">>)', 'IOEnvExec([Z |-> "1"], <<"echo", "c">>)', 'IOExec(<<"false">>)']
def expr(r, names):
    a, b = r.choice(names), r.choice(names)
    return r.choice([a, a, a, f'({a} = {b})', f'{{{a}, {b}}}', f'TLCEval({a})', f'{a}.stdout', f'<<{a}, {b}>>',
        f'[{a} EXCEPT !.exitValue = 7]', f'DOMAIN {a}', f'({a} \\in {{{b}}})', f'({a} # {b})', f'[k |-> {a}, a |-> 1]',
        f'ToString({a})', f'TLCEval(<<{a}, {b}>>)', f'Cardinality({{{a}, {b}}})', f'{{x \\in {{{a}, {b}}} : x.exitValue = 0}}',
        f'[i \\in 1..2 |-> IF i = 1 THEN {a} ELSE {b}]', f'(CHOOSE x \\in {{{a}, {b}}} : TRUE)', f'{{x.stdout : x \\in {{{a}, {b}}}}}'])
def model(seed):
    r = random.Random(seed); top = [f'D{i}' for i in range(r.randint(0, 2))]; regs = []
    defs = '\n'.join(f'{d} == {r.choice(CALLS)}' for d in top)
    step, blocks = 0, []
    for b in range(r.randint(1, 3)):
        lets = [f'r{i}' for i in range(r.randint(1, 2))]; lt = ' '.join(f'{x} == {r.choice(CALLS * 2 + top)}' for x in lets)
        names = lets * 2 + top + [f'TLCGet({g})' for g in regs]; acts = []
        for _ in range(r.randint(1, 3)):
            step += 1
            if r.random() < .2: g = r.randint(1, 2); acts.append(f'TLCSet({g}, {r.choice(names)})'); regs.append(g)
            else: acts.append(f'PrintT(<<"T", {step}, {expr(r, names)}>>)')
        blocks.append(f'LET {lt} IN ' + ' /\\ '.join(acts))
    use = r.choice(['"none"'] + top + [f'TLCGet({g})' for g in regs]); inv = f'PrintT(<<"T", 99, {use}>>)' if r.random() < .5 else 'TRUE'
    tla = f"""---- MODULE R ----
EXTENDS Naturals, Sequences, FiniteSets, TLC, IOUtils
VARIABLES n, v
{defs}
{chr(10).join('ASSUME ' + b for b in blocks)}
Init == n = 0 /\\ v = {use if r.random() < .4 else 0}
Next == n < 2 /\\ n' = n + 1 /\\ v' = v
Inv == {inv}
====
"""
    return tla, 'INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n'
def said(text):
    out, i = [], 0
    while (j := text.find('<<"T"', i)) >= 0:
        k, depth, quote = j, 0, False
        while k < len(text):
            c = text[k]
            if c == '\\' and quote: k += 2; continue
            if c == '"': quote = not quote
            elif not quote and text[k:k+2] == '<<': depth += 1; k += 1
            elif not quote and text[k:k+2] == '>>':
                depth -= 1; k += 1
                if not depth: break
            k += 1
        out.append(re.sub(r'\s+', '', text[j:k+1])); i = k + 1
    return out
def one(seed):
    tla, cfg = model(seed)
    with tempfile.TemporaryDirectory() as d:
        pathlib.Path(d, 'R.tla').write_text(tla); pathlib.Path(d, 'R.cfg').write_text(cfg)
        p = subprocess.run(['java','-XX:+UseSerialGC','-Xmx1g','-cp',f'{JAR}:{CM}','tlc2.TLC','-workers','1','-metadir',d+'/m','-config','R.cfg','R.tla'],cwd=d,capture_output=True,text=True,timeout=120)
        c = re.findall(r'(\d+) states generated, (\d+) distinct', p.stdout)
        want = (p.returncode, *map(int, c[-1])) if c else (p.returncode, None, None); shown = said(p.stdout); res = {}
        for w, b in ((BIN,'interp'), (BIN,'jit'), (BIN,'auto'), (V,'old interp'), (V,'old jit'), (V,'old auto')):
            q = subprocess.run([w,'check','R.tla','R.cfg','--cpu','--cpu-backend',b.split()[-1],'--threads','1','--no-cache','--json'],cwd=d,capture_output=True,text=True,timeout=300)
            v = json.loads(q.stdout); s = v.get('stats') or {}
            if q.returncode == 1: res[b] = 'stop: ' + str((v.get('error') or {}).get('message'))[:110]; continue
            got = said('\n'.join(x if isinstance(x, str) else json.dumps(x) for x in v.get('prints') or []))
            same = q.returncode == want[0] and got == shown and (want[0] != 0 or (s.get('generated'), s.get('distinct')) == want[1:])
            res[b] = 'same' if same else f'WRONG exit {q.returncode} want {want} first difference {next(((x, y) for x, y in zip(shown + [None]*9, got + [None]*9) if x != y), None)}'
        return seed, want, res, tla
start = int(sys.argv[2]) if len(sys.argv) > 2 else 0; tally = collections.Counter(); lost = collections.Counter()
with cf.ThreadPoolExecutor(int(os.environ.get('JOBS', 4))) as ex:
    for seed, want, res, tla in ex.map(one, range(start, start + N)):
        for b in ('interp', 'jit', 'auto'):
            new, old = res[b], res['old ' + b]; kind = lambda x: x.split()[0].strip(':')
            tally[b, 'old ' + kind(old), 'new ' + kind(new)] += 1
            if old == 'same' and new != 'same':
                lost[b, new] += 1
                if lost[b, new] <= 3: print('LOST', seed, b, new, tla, sep='\n', flush=True)
for k, n in lost.most_common(): print('lost', n, k)
for k, n in sorted(tally.items(), key=str): print(n, k)
print(N, 'specs')
P
python3 /tmp/records.py "${COUNT:-400}" "${FROM:-0}"
