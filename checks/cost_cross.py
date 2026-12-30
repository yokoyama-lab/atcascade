"""Cross-check the cost certificate on distinct multipliers by modular powers."""
import re, sys
from itertools import product
from pathlib import Path
from cost65 import weights
if not __debug__:
    raise RuntimeError('Enable Python assertions to run the verifier.')
def read_table(file):
    rows=Path(file).read_text().split(r'$w$ & $p$\\')[1].split(r'\bottomrule')[0].split(r'\midrule')[1]
    d={}
    for line in rows.strip().splitlines():
        left,right=line.strip().split('&')
        if left.strip(): w=int(left.strip(' $'))
        for p in map(int,re.findall('[0-9]+',right)):
            assert p not in d
            d[p]=w
    return d

def values(K):
    basic=set()
    extended=set()
    for s,t in product((-1,1),repeat=2):
        powers=[1<<i for i in range(K+1)]
        for k,a in enumerate(powers[1:],1):
            basic.add(a+s)
            extended.update(a+t*b+s for b in powers[:k])
    return basic-{1},extended-{0,1}
def ratings(W,K):
    A,X=values(K)
    top=max(X)
    L=dict.fromkeys(A|X,0)
    for p,w in W.items():
        if p>top:continue
        u=p
        while u<=top:
            for v in L:
                if not v%u:L[v]+=w
            u*=p
    return A,X,L
if __name__=='__main__':
    for file in sys.argv[1:]:
        assert read_table(file)==weights
        print(file,'all weights match')
    A,X,L=ratings(weights,65)
    assert len(L)==8133 and set(L[i] for i in A)=={0}
    assert max(abs(L[i]) for i in X)==2 and L[2]==0 and weights[1361]==9
    print('distinct basic',len(A),'extended',len(X),'union',len(L),'min/max',min(L.values()),max(L.values()))
    g=2**66-2**33-1
    # Explicit failure of this certificate outside its claimed domain.
    A,X,L=ratings(weights,66)
    bad=sorted(v for v in L if abs(L[v])>2 or (v in A and L[v]))
    assert bad and bad[0]==g
    print('at 66 the same weights fail on',g,'score',L[g],'bad values',len(bad))
    print('PASS')
