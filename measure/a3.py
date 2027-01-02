from load import *
def why(r):
    m=r.get('msg','').split('Compilation stopped because ')[-1]; c=r.get('comp') or {}
    return f"{c.get('outcome')}/{c.get('reason')}"
for m in ['compact64','compact','spill','cspill','autoram','ckpt','pause']:
    lost=[c for c in D if ans(D[c].get(('v4',m))) and not ans(D[c][('new',m)])]
    ok=[c for c in lost if ans(D[c]['new','plain'])]
    eq=[c for c in ok if key(D[c]['new','plain'])==key(D[c]['v4',m])]
    print('==',m,'lost',len(lost),'plain answers',len(ok),'same as v4',len(eq),'full same',sum(key(D[c]['new','plain'],1)==key(D[c]['v4',m],1) for c in eq))
    if m in('compact64','pause'):
        for c in lost:
            if c not in eq: print('   differ',c,why(D[c]['new',m]),key(D[c]['new','plain']) if c in ok else 'noplain '+str(D[c]['new','plain'].get('msg'))[:90],key(D[c]['v4',m]), 'v4plain',key(D[c]['v4','plain']))
    print('  ',collections.Counter(why(D[c]['new',m]) for c in lost).most_common())
