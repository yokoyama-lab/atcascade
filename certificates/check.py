"""Self-contained verification. Extra integer weights on composite coprime blocks.
Use --pure for a slower Python-only check in place of proofcheck.cpp."""
import math, json, sys, subprocess
from pathlib import Path
from math import gcd, isqrt, prod
if not __debug__:
    raise RuntimeError('Enable Python assertions to run the verifier.')
def val(n,p):
    e=0
    while n%p==0:e+=1;n//=p
    return e
def check(t,K,pure=False,mutation=False):
    assert t in (2593,5009) and K>=1
    for p in [1567,2593,9883,71119,5009]:
        assert 2<=p and all(p%j for j in range(2,isqrt(p)+1))
    c=json.loads(Path(f'cert-{t}-{K}.json').read_text())
    assert c['target']==t and c['K']==K and type(c['scale'])==int and c['scale']!=0
    terms=[(int(d),w) for d,w in c['terms']]
    if mutation:terms[0]=(terms[0][0],2*terms[0][1])
    assert all(d>1 and type(w)==int and w for d,w in terms)
    D=prod(d for d,w in terms)
    assert gcd(D,t)==1
    for d,w in terms:assert gcd(d,D//d)==1
    def phi(g):
        if t==5009:return val(g,t)
        return val(g,1567)-val(g,2593)-val(g,9883)+val(g,71119)
    assert phi(t)!=0
    S={2}
    for i in range(1,K+1):
        for delta in [-1,1]:
            center=(1<<i)+delta
            S.add(center)
            S.update(center+sign*(1<<j) for j in range(i) for sign in (1,-1))
    S.discard(0);S.discard(1)
    total=0;used=set();overlap={}
    for g in S:
        assert g>1
        base=phi(g)
        if not base:
            if pure:assert gcd(g,D)==1
            continue
        total+=1
        h=g;s=base*c['scale']
        for d,w in terms:
            if h%d:continue
            while h%d==0:
                s+=w;h//=d;used.add(d)
            overlap.setdefault(d,[]).append(g)
        assert gcd(h,D)==1,(t,K,g)
        assert s==0,('nonzero weight',t,K,g,s)
    assert len(used)==len(terms)
    if not pure:
        # Allow the full decimal modulus when communicating with GMP.
        if hasattr(sys,'set_int_max_str_digits'):sys.set_int_max_str_digits(0)
        assert subprocess.check_output(['./proofcheck'],input=f'{K} {t} {D}\n',text=True).strip()=='1'
    print('VERIFIED',t,K,'size',len(S),'nonzero',total,'terms',len(terms),'shared',sum(len(g)>1 for g in overlap.values()),'phiT',phi(t)*c['scale'],flush=True)
    for d,g in overlap.items():
        if len(g)>1:print('shared',d,sorted(g))
if __name__=='__main__':
    if not any(not x.startswith('--') for x in sys.argv[1:]):
        raise SystemExit('Specify at least one cert-T-K.json')
    for name in sys.argv[1:]:
        if name.startswith('--'):continue
        _,t,k=Path(name).stem.split('-')
        check(int(t),int(k),'--pure' in sys.argv,'--mutate' in sys.argv)
